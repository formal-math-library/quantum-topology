import Canon.AlgebraicGeometry.DModule.Holonomic.Regular
import Canon.Lemmas.ComplementaryLemmas.RegularSingularity.OpenSubset
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.CategoryTheory.Triangulated.Opposite.OpOp
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Sheaves.Abelian

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Pretriangulated MvPolynomial

universe w w' v u

namespace DModule.RegularSanity

open Algebra ComplementaryLemmas.RegularSingularity

section Bernstein

variable (k : Type) [Field k] [CharZero k]

/-- Every element of a zero module is zero. -/
theorem eq_zero_of_isZero {A : Type} [Ring A] {M : ModuleCat.{0} A} (hM : IsZero M) (m : M) :
    m = 0 := by
  have h : (𝟙 M : M ⟶ M) = 0 := hM.eq_of_src _ _
  simpa only [ModuleCat.hom_id, LinearMap.id_coe, id_eq, ModuleCat.hom_zero,
    LinearMap.zero_apply] using congrArg (fun f : M ⟶ M => f.hom m) h

/-- Left derived functors vanish on zero objects. -/
theorem isZero_leftDerived_obj {C D : Type*} [Category C] [Abelian C]
    [HasProjectiveResolutions C] [Category D] [Abelian D] (G : C ⥤ D) [G.Additive] (j : ℕ)
    {X : C} (hX : IsZero X) : IsZero ((G.leftDerived j).obj X) := by
  have : Projective X := hX.projective
  refine IsZero.of_iso ?_ ((ProjectiveResolution.self X).isoLeftDerivedObj G j)
  exact Functor.map_isZero _ (Functor.map_isZero _
    (Functor.map_isZero (ChainComplex.single₀ C) hX))

omit [CharZero k] in
/-- A zero module has RS at every chart. -/
theorem hasRegularSingularities_of_isZero {R : Type} [CommRing R] [Algebra k R]
    {S : Subalgebra k R} {t : R} {M : ModuleCat.{0} (diffOp k R)} (hM : IsZero M) :
    HasRegularSingularities M S t := fun m =>
  ⟨∅, by rw [eq_zero_of_isZero hM m]; exact zero_mem _,
    fun Q _ x _ => by rw [eq_zero_of_isZero hM (Q • x)]; exact zero_mem _⟩

omit [CharZero k] in
/-- A zero `D_X`-module is regular. -/
theorem isRegularDModule_of_isZero {B : Type} [CommRing B] [Algebra k B]
    {F : ModuleCat.{0} (diffOp k B)} (hF : IsZero F) : IsRegularDModule F :=
  fun R _ _ hR hk φ j => by
    have h := isZero_leftDerived_obj (ModuleCat.balancedTensor (D := diffOp k B)
      (E := diffOp k R) (diffOpAlong φ)) j hF
    refine ⟨hR, hk,
      ⟨⟨∅, Submodule.eq_top_iff'.2 fun m => by rw [eq_zero_of_isZero h m]; exact zero_mem _⟩⟩,
      1, one_mem _, fun _ _ _ ψ hψ => ⟨isDedekindDomain_away ψ (one_mem _) hψ,
        finiteType_away ψ hψ, ⟨∅, fun m => ⟨0, ?_⟩⟩,
        fun _ _ _ _ _ _ _ _ _ _ _ => hasRegularSingularities_of_isZero k
          (Functor.map_isZero _ (Functor.map_isZero _ h))⟩⟩
    rw [eq_zero_of_isZero (Functor.map_isZero _ h) (_ • m)]; exact zero_mem _

/-- An empty space has dimension `⊥`. -/
lemma topologicalKrullDim_of_isEmpty (T : Type) [TopologicalSpace T] [IsEmpty T] :
    topologicalKrullDim T = ⊥ :=
  Order.krullDim_eq_bot_iff.2 ⟨fun Z => IsEmpty.false Z.isIrreducible.nonempty.some⟩

/-- `σ_0(1) = 1`. -/
lemma symbol_zero_one (n : ℕ) :
    symbol k n 0 ((1 : diffOp k (MvPolynomial (Fin n) k)) :
      Module.End k (MvPolynomial (Fin n) k)) = 1 := by
  simp only [symbol, Finset.Nat.antidiagonalTuple_zero_right, OneMemClass.coe_one,
    Finset.sum_singleton, Pi.zero_apply, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one,
    inv_one, pow_zero, List.ofFn_const, List.prod_replicate, one_pow, Module.End.one_apply,
    map_one, mul_one]

variable {k} in
/-- A zero module has unit characteristic ideal for every filtration. -/
lemma charIdeal_eq_top {n : ℕ} {F : Type} [AddCommGroup F]
    [Module (diffOp k (MvPolynomial (Fin n) k)) F] [Subsingleton F]
    (θ : DModuleFiltration k (MvPolynomial (Fin n) k) F) : charIdeal θ = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  refine Ideal.subset_span ⟨0, 1, ?_, fun j m _ => ?_, (symbol_zero_one k n).symm⟩
  · refine (mem_diffOpOrderLT_succ _ _ _).2 fun b => ?_
    rw [diffOpOrderLT_zero, Submodule.mem_bot]
    refine LinearMap.ext fun x => ?_
    simp only [diffOpCommutator, OneMemClass.coe_one, AlgHom.coe_id, id_eq, LinearMap.sub_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, Module.End.one_apply,
      sub_self, LinearMap.zero_apply]
  · rw [Subsingleton.elim ((1 : diffOp k (MvPolynomial (Fin n) k)) • m) 0]
    exact zero_mem _

/-- The filtration `F^j = 0` of a zero module. -/
def botFiltration (n : ℕ) (F : Type) [AddCommGroup F]
    [Module (diffOp k (MvPolynomial (Fin n) k)) F] [Subsingleton F] :
    DModuleFiltration k (MvPolynomial (Fin n) k) F where
  piece _ := ⊥
  smul_mem _ _ m _ := by rw [Subsingleton.elim m 0, smul_zero]; exact zero_mem _
  exhaustive m := ⟨0, by rw [Subsingleton.elim m 0]; exact zero_mem _⟩

/-- The zero module is holonomic. -/
theorem holonomic_of_subsingleton {n : ℕ}
    (F : ModuleCat.{0} (diffOp k (MvPolynomial (Fin n) k))) [Subsingleton F] :
    holonomic k n F := by
  refine ⟨⟨⟨∅, eq_top_iff.2 fun m _ => by rw [Subsingleton.elim m 0]; exact zero_mem _⟩⟩, ?_⟩
  have hS : singularSupport k n F = ∅ := by
    refine Set.subset_empty_iff.1 ((Set.iInter₂_subset (botFiltration k n F) ?_).trans
      (PrimeSpectrum.zeroLocus_empty_iff_eq_top.2 (charIdeal_eq_top _)).subset)
    exact ⟨∅, fun j => AddSubgroup.ext fun m => by
      rw [Subsingleton.elim m 0]
      exact iff_of_true (zero_mem _) (zero_mem _)⟩
  rw [hS, topologicalKrullDim_of_isEmpty]
  exact bot_le

omit [CharZero k] in
/-- `O_X^{(ℕ)}` is not a finitely generated `D_X`-module. -/
theorem not_finite_finsupp {B : Type} [CommRing B] [Algebra k B] [Nontrivial B] :
    ¬ Module.Finite (diffOp k B) (ℕ →₀ B) := by
  rintro ⟨s, hs⟩
  set T : Set ℕ := ⋃ f ∈ (s : Set (ℕ →₀ B)), (f.support : Set ℕ)
  have hT : T.Finite := s.finite_toSet.biUnion fun f _ => f.support.finite_toSet
  obtain ⟨n, hn⟩ := hT.infinite_compl.nonempty
  have hle : Submodule.span (diffOp k B) (s : Set (ℕ →₀ B)) ≤ Finsupp.supported B (diffOp k B) T :=
    Submodule.span_le.2 fun f hf =>
      (Finsupp.mem_supported _ _).2
        (Set.subset_biUnion_of_mem (u := fun f => (f.support : Set ℕ)) hf)
  have h1 := hle (hs ▸ Submodule.mem_top : Finsupp.single n (1 : B) ∈ _)
  rw [Finsupp.mem_supported, Finsupp.support_single _ one_ne_zero, Finset.coe_singleton,
    Set.singleton_subset_iff] at h1
  exact hn h1

/-- Degenerate: the zero `D_X`-module is in `RS(D_X)`.
Catalogue: rt-not-category-regular-holonomic-d-modules. -/
theorem regularHolonomic_of_subsingleton {n : ℕ}
    (F : ModuleCat.{0} (diffOp k (MvPolynomial (Fin n) k))) [Subsingleton F] :
    regularHolonomic k n F :=
  ⟨holonomic_of_subsingleton k F, isRegularDModule_of_isZero k (ModuleCat.isZero_of_subsingleton F)⟩

/-- Non-instance: `O_X^{(ℕ)}` is not in `RS(D_X)` (it is not finitely generated).
Catalogue: rt-not-category-regular-holonomic-d-modules. -/
theorem not_regularHolonomic_finsupp (n : ℕ) :
    ¬ regularHolonomic k n
      (ModuleCat.of (diffOp k (MvPolynomial (Fin n) k)) (ℕ →₀ MvPolynomial (Fin n) k)) :=
  fun h => not_finite_finsupp k h.1.1

variable (n : ℕ) [HasDerivedCategory.{w} (ModuleCat.{0} (diffOp k (MvPolynomial (Fin n) k)))]

/-- Agreement: `D_RS(D_X) ⊆ D_hol(D_X)`, the bounded complexes with holonomic cohomology.
Catalogue: rt-not-category-regular-holonomic-d-modules. -/
theorem derivedRegularHolonomic_le_boundedWith_holonomic :
    derivedRegularHolonomic k n ≤ DerivedCategory.boundedWith (holonomic k n) :=
  fun _ h => ⟨h.1, fun i => (h.2 i).1⟩

/-- Degenerate: a zero complex is in `D_RS(D_X)`.
Catalogue: rt-not-category-regular-holonomic-d-modules. -/
theorem derivedRegularHolonomic_of_isZero
    {K : DerivedCategory (ModuleCat.{0} (diffOp k (MvPolynomial (Fin n) k)))} (hK : IsZero K) :
    derivedRegularHolonomic k n K := by
  have hH (i : ℤ) : IsZero ((DerivedCategory.homologyFunctor _ i).obj K) :=
    (DerivedCategory.isGE_iff K (i + 1)).1
      (DerivedCategory.TStructure.t.isGE_of_isZero hK (i + 1)) i (by omega)
  refine ⟨⟨⟨0, DerivedCategory.TStructure.t.isGE_of_isZero hK 0⟩,
    ⟨0, DerivedCategory.TStructure.t.isLE_of_isZero hK 0⟩⟩, fun i => ⟨?_,
      isRegularDModule_of_isZero k (hH i)⟩⟩
  have : Subsingleton ((DerivedCategory.homologyFunctor
      (ModuleCat.{0} (diffOp k (MvPolynomial (Fin n) k))) i).obj K) :=
    ⟨fun a b => (eq_zero_of_isZero (hH i) a).trans (eq_zero_of_isZero (hH i) b).symm⟩
  exact holonomic_of_subsingleton k _

/-- Non-instance: `O_X^{(ℕ)}[0]` is not in `D_RS(D_X)` (`H⁰` is not finitely generated).
Catalogue: rt-not-category-regular-holonomic-d-modules. -/
theorem single_finsupp_not_mem_derivedRegularHolonomic :
    ¬ derivedRegularHolonomic k n ((DerivedCategory.singleFunctor _ 0).obj
      (ModuleCat.of (diffOp k (MvPolynomial (Fin n) k)) (ℕ →₀ MvPolynomial (Fin n) k))) := by
  rintro ⟨-, h⟩
  exact not_finite_finsupp k ((Module.Finite.equiv_iff
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).toLinearEquiv).1 (h 0).1.1)

end Bernstein

section SheafHelpers

variable {k : Type u} [Field k]

/-- The inverse image of a constant sheaf is constant (both functors are left adjoint to
global sections). -/
def constantSheafPullbackIso {T X : TopCat.{u}} (f : T ⟶ X) :
    constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k) ⋙
        TopCat.Sheaf.pullback (ModuleCat.{u} k) f ≅
      constantSheaf (Opens.grothendieckTopology T) (ModuleCat.{u} k) :=
  ((constantSheafAdj _ _ isTerminalTop).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) f)).leftAdjointUniq
    ((constantSheafAdj _ _ isTerminalTop).ofNatIsoRight (Iso.refl _))

/-- A constant sheaf is locally constant (its restriction to `U = ⊤` is the inverse image
along the open embedding `⊤ ↪ X`, again constant). -/
theorem isLocallyConstant_of_iso_constantSheaf {X : TopCat.{u}} {F : X.Sheaf (ModuleCat.{u} k)}
    {A : ModuleCat.{u} k}
    (e : F ≅ (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj A) :
    F.IsLocallyConstant := fun _ =>
  ⟨⊤, trivial, Sheaf.isConstant_of_iso _ ((⊤ : Opens X).sheafRestrict.mapIso e ≪≫
    (((⊤ : Opens X).isOpenEmbedding.sheafPullbackIso (ModuleCat.{u} k)).app _).symm ≪≫
      (constantSheafPullbackIso _).app A)⟩

/-- Local constancy is invariant under isomorphism. -/
theorem isLocallyConstant_of_iso {X : TopCat.{u}} {F G : X.Sheaf (ModuleCat.{u} k)} (e : F ≅ G)
    (hF : F.IsLocallyConstant) : G.IsLocallyConstant := fun x => by
  obtain ⟨U, hx, hU⟩ := hF x
  exact ⟨U, hx, Sheaf.isConstant_congr (i := U.sheafRestrict.mapIso e)⟩

/-- The inclusion of a subset, as a morphism of `TopCat`. -/
abbrev subsetInclusion {X : TopCat.{u}} (A : Set X) : TopCat.of ↥A ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Inverse image is functorial, `(g ≫ f)^* ≅ g^* ∘ f^*` (both are left adjoint to
`f_* ∘ g_* = (g ≫ f)_*`). -/
def pullbackComp {T T' X : TopCat.{u}} (g : T' ⟶ T) (f : T ⟶ X) :
    TopCat.Sheaf.pullback (ModuleCat.{u} k) f ⋙ TopCat.Sheaf.pullback (ModuleCat.{u} k) g ≅
      TopCat.Sheaf.pullback (ModuleCat.{u} k) (g ≫ f) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) f).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) g)).leftAdjointUniq
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) (g ≫ f)).ofNatIsoRight
      (Iso.refl _))

/-- Restriction to an open `U` is the inverse image along `U ↪ X`. -/
def sheafRestrictIsoPullback {X : TopCat.{u}} (U : Opens X)
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)) :
    U.sheafRestrict.obj F ≅ (TopCat.Sheaf.pullback (ModuleCat.{u} k) U.inclusion').obj F :=
  ((U.isOpenEmbedding.sheafPullbackIso (ModuleCat.{u} k)).app F).symm

/-- Local constancy passes to nearby maps. If `F` pulled back to `A ⊆ X` is locally
constant, `g : T ⟶ X`, and `g t` has an open neighbourhood `O` with `g⁻¹ O ⊆ g⁻¹ A`, then `F`
pulled back along `V ↪ T ⟶ X` is constant for some open `V ∋ t`. -/
theorem exists_isConstant_pullback {T X : TopCat.{u}} (g : T ⟶ X)
    {F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)} {A : Set X}
    (hA : ((TopCat.Sheaf.pullback (ModuleCat.{u} k) (subsetInclusion A)).obj F).IsLocallyConstant)
    (O : Opens X) (hO : ∀ t, g t ∈ O → g t ∈ A) (t : T) (ht : g t ∈ O) :
    ∃ V : Opens T, t ∈ V ∧ ((TopCat.Sheaf.pullback (ModuleCat.{u} k)
      (V.inclusion' ≫ g)).obj F).IsConstant (Opens.grothendieckTopology _) := by
  obtain ⟨W, hW, hc⟩ := hA ⟨g t, hO t ht⟩
  obtain ⟨O', hO', hWO'⟩ := isOpen_induced_iff.1 W.2
  let V : Opens T := ⟨g ⁻¹' ((O : Set X) ∩ O'), (O.2.inter hO').preimage g.hom.continuous⟩
  have hV : ∀ v : V, ((⟨g v.1, hO _ v.2.1⟩ : A) ∈ W) := fun v => by
    change _ ∈ W.carrier
    rw [← hWO']
    exact v.2.2
  let h : TopCat.of V ⟶ TopCat.of W := TopCat.ofHom ⟨fun v => ⟨⟨g v.1, hO _ v.2.1⟩, hV v⟩,
    by fun_prop⟩
  have hh : V.inclusion' ≫ g = h ≫ W.inclusion' ≫ subsetInclusion A := rfl
  refine ⟨V, ⟨ht, ?_⟩, ?_⟩
  · change _ ∈ W.carrier at hW
    rw [← hWO'] at hW
    exact hW
  rw [hh]
  obtain ⟨B, ⟨e⟩⟩ := hc.mem_essImage
  exact Sheaf.isConstant_of_iso _ (((pullbackComp h _).app F).symm ≪≫
    (TopCat.Sheaf.pullback _ h).mapIso (((pullbackComp W.inclusion' (subsetInclusion A)).app F).symm
      ≪≫ (sheafRestrictIsoPullback W _).symm ≪≫ e.symm) ≪≫ (constantSheafPullbackIso h).app B)

/-- Local constancy of an inverse image to a subspace depends only on the subspace and on
the sheaf up to isomorphism. -/
theorem isLocallyConstant_pullback_congr {X : TopCat.{u}} {A B : Set X} (hAB : A = B)
    {F G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)} (e : F ≅ G)
    (hF : ((TopCat.Sheaf.pullback (ModuleCat.{u} k) (subsetInclusion A)).obj F).IsLocallyConstant) :
    ((TopCat.Sheaf.pullback (ModuleCat.{u} k) (subsetInclusion B)).obj G).IsLocallyConstant := by
  subst hAB
  exact isLocallyConstant_of_iso ((TopCat.Sheaf.pullback _ _).mapIso e) hF

end SheafHelpers

section Mebkhout

open Pretriangulated.Opposite ZeroObject

variable {𝒟 : Type v} [Category.{w} 𝒟] [HasZeroObject 𝒟] [HasShift 𝒟 ℤ] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive] [Pretriangulated 𝒟] {X : TopCat.{u}} {k : Type u}
  [Field k] [HasDerivedCategory.{w'} (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k))]
  (S : SolutionData 𝒟 X k) (M : 𝒟)

/-- Degenerate: `Z = supp M` is a singular support (`W = ∅`), so `sing(M) ⊆ supp M`.
Catalogue: rt-def-singular-support-regular-holonomic-complex. -/
theorem singularSupport_le_support : S.singularSupport M ≤ S.support M :=
  sInf_le ⟨S.analytic_support M, S.singularLocus_le _ (S.analytic_support M), le_rfl,
    fun _ x => absurd x.2 (by
      simp only [sdiff_self, Set.bot_eq_empty, Set.mem_empty_iff_false, not_false_eq_true])⟩

/-- `sing(M)` is closed analytic: an intersection of closed analytic singular supports.
Catalogue: rt-def-singular-support-regular-holonomic-complex. -/
theorem analytic_singularSupport : S.analytic (S.singularSupport M) :=
  S.analytic_sInf _ fun _ hZ => hZ.1

/-- `Sing(supp M) ⊆ sing(M)`.
Catalogue: rt-def-singular-support-regular-holonomic-complex. -/
theorem singularLocus_le_singularSupport :
    S.singularLocus (S.support M) ≤ S.singularSupport M :=
  le_sInf fun _ hZ => hZ.2.1

/-- Minimality: if the solutions are locally constant off `Sing Y`, then `sing(M) = Sing Y`.
Catalogue: rt-def-singular-support-regular-holonomic-complex. -/
theorem singularSupport_eq_singularLocus
    (h : S.IsSingularSupport M (S.singularLocus (S.support M))) :
    S.singularSupport M = S.singularLocus (S.support M) :=
  le_antisymm (sInf_le h) (singularLocus_le_singularSupport S M)

/-- Characterisation 1: `sing(M)` is itself a singular support, Mebkhout's ⸢the⸣ singular support.
Local constancy glues over `Y ∖ sing(M) = ⋃_Z (Y ∖ Z)`, each `Y ∖ Z` open in `Y ∖ sing(M)`.
Catalogue: rt-def-singular-support-regular-holonomic-complex. -/
theorem isSingularSupport_singularSupport : S.IsSingularSupport M (S.singularSupport M) := by
  refine ⟨analytic_singularSupport S M, singularLocus_le_singularSupport S M,
    singularSupport_le_support S M, fun i x => ?_⟩
  obtain ⟨Z, hZ, hxZ⟩ : ∃ Z, S.IsSingularSupport M Z ∧ x.1 ∉ (Z : Set X) := by
    have hx : x.1 ∉ ((sInf {Z | S.IsSingularSupport M Z} : Closeds X) : Set X) := x.2.2
    rw [Closeds.coe_sInf, Set.mem_iInter₂] at hx
    obtain ⟨Z, hZ, hxZ⟩ := not_forall₂.1 hx
    exact ⟨Z, hZ, hxZ⟩
  obtain ⟨V, hxV, hV⟩ := exists_isConstant_pullback (subsetInclusion _) (hZ.2.2.2 i)
    ⟨(Z : Set X)ᶜ, Z.isClosed.isOpen_compl⟩ (fun t ht => ⟨t.2.1, ht⟩) x hxZ
  obtain ⟨B, ⟨e⟩⟩ := hV.mem_essImage
  exact ⟨V, hxV, Sheaf.isConstant_of_iso _ (sheafRestrictIsoPullback V _ ≪≫
    (pullbackComp V.inclusion' (subsetInclusion _)).app _ ≪≫ e.symm)⟩

/-- `sing(M)` is invariant under isomorphism: `M ≅ N → sing(M) = sing(N)` (`supp` is, and
`S(M) ≅ S(N)`).
Catalogue: rt-def-singular-support-regular-holonomic-complex. -/
theorem singularSupport_congr {M N : 𝒟} (e : M ≅ N) :
    S.singularSupport M = S.singularSupport N := by
  have transport : ∀ {Y Y' : Closeds X} (_ : Y = Y') (Z : Closeds X)
      {F G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)} (_ : F ≅ G),
      TopCat.Sheaf.IsLocallyConstant ((TopCat.Sheaf.pullback (ModuleCat.{u} k)
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
          TopCat.of ↥((Y : Set X) \ (Z : Set X)) ⟶ X)).obj F) →
      TopCat.Sheaf.IsLocallyConstant ((TopCat.Sheaf.pullback (ModuleCat.{u} k)
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
          TopCat.of ↥((Y' : Set X) \ (Z : Set X)) ⟶ X)).obj G) := by
    intro Y Y' h Z F G e hF
    subst h
    exact isLocallyConstant_of_iso ((TopCat.Sheaf.pullback _ _).mapIso e) hF
  have key : ∀ {M N : 𝒟} (e : M ≅ N) (Z : Closeds X), S.IsSingularSupport M Z →
      S.IsSingularSupport N Z := by
    intro M N e Z ⟨hA, h₁, h₂, h₃⟩
    refine ⟨hA, S.support_congr e ▸ h₁, S.support_congr e ▸ h₂, fun i => ?_⟩
    exact transport (S.support_congr e) Z ((DerivedCategory.homologyFunctor _ i).mapIso
      (S.solution.mapIso e.symm.op)) (h₃ i)
  unfold SolutionData.singularSupport
  congr 1
  exact Set.ext fun Z => ⟨key e Z, key e.symm Z⟩

/-- Degenerate: a complex with empty support has empty singular support.
Catalogue: rt-def-singular-support-regular-holonomic-complex. -/
theorem singularSupport_eq_bot (h : S.support M = ⊥) : S.singularSupport M = ⊥ := by
  rw [eq_bot_iff, ← h]
  exact singularSupport_le_support S M

/-- Test, hypothesis form: `sing(O_X) = ∅`. If `supp M = X`, `Sing X = ∅` and
`S(M) ≅ k_X[0]` (Mebkhout's `M = O_X`, whose solutions are the constant sheaf), then every
`ℋ^i(S(M))` is constant (`k_X` for `i = 0`, zero otherwise), so `∅` is a singular support.
Catalogue: rt-def-singular-support-regular-holonomic-complex. -/
theorem singularSupport_eq_bot_of_solution_iso_constant (hY : S.support M = ⊤)
    (hSing : S.singularLocus ⊤ = ⊥)
    (hS : S.solution.obj (op M) ≅ (DerivedCategory.singleFunctor _ 0).obj
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj (ModuleCat.of k k))) :
    S.singularSupport M = ⊥ := by
  refine eq_bot_iff.2 (sInf_le ⟨S.analytic_bot, by rw [hY, hSing], bot_le, fun i => ?_⟩)
  obtain ⟨A, ⟨e⟩⟩ : ∃ A : ModuleCat.{u} k, Nonempty (S.solutionCohomology M i ≅
      (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj A) := by
    by_cases hi : i = 0
    · subst hi
      exact ⟨_, ⟨(DerivedCategory.homologyFunctor _ 0).mapIso hS ≪≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _⟩⟩
    · refine ⟨0, ⟨IsZero.iso (IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ i).mapIso hS))
        (Functor.map_isZero (presheafToSheaf _ _) (Functor.isZero _ fun _ ↦ isZero_zero _))⟩⟩
      rcases lt_or_gt_of_ne hi with h | h
      · exact DerivedCategory.isZero_of_isGE _ 0 i h
      · exact DerivedCategory.isZero_of_isLE _ 0 i h
  exact isLocallyConstant_of_iso_constantSheaf
    ((TopCat.Sheaf.pullback _ _).mapIso e ≪≫ (constantSheafPullbackIso _).app A)

/-- Test, hypothesis form: `sing(O_X(*D)) = D` for `D = {x₀}`. If `supp M = X`, `Sing X = ∅`,
`S(M) ≅ F[0]` with `F` locally constant off `closure {x₀}` but constant on no open neighbourhood
of `x₀` (Mebkhout's `M = O_X(*0)` on `X = ℂ`, whose solutions are `j_! k_U`, `U = X ∖ {0}`), then
`sing(M) = closure {x₀}`.
Catalogue: rt-def-singular-support-regular-holonomic-complex. -/
theorem singularSupport_eq_closure_singleton (x₀ : X) (hY : S.support M = ⊤)
    (hSing : S.singularLocus ⊤ = ⊥) (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k))
    (hS : S.solution.obj (op M) ≅ (DerivedCategory.singleFunctor _ 0).obj F)
    (hF : ((TopCat.Sheaf.pullback (ModuleCat.{u} k)
      (subsetInclusion (Closeds.closure {x₀} : Set X)ᶜ)).obj F).IsLocallyConstant)
    (hx₀ : ∀ U : Opens X, x₀ ∈ U →
      ¬ (U.sheafRestrict.obj F).IsConstant (Opens.grothendieckTopology U)) :
    S.singularSupport M = Closeds.closure {x₀} := by
  have h₀ : S.solutionCohomology M 0 ≅ F := (DerivedCategory.homologyFunctor _ 0).mapIso hS ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _
  refine le_antisymm (sInf_le ⟨S.analytic_closure_singleton x₀, by rw [hY, hSing]; exact bot_le,
    by rw [hY]; exact le_top, fun i => ?_⟩) (le_sInf fun Z hZ => ?_)
  · have hset : (Closeds.closure {x₀} : Set X)ᶜ =
        (S.support M : Set X) \ (Closeds.closure {x₀} : Set X) := by
      rw [hY, Closeds.coe_top, Set.compl_eq_univ_sdiff]
    by_cases hi : i = 0
    · subst hi
      exact isLocallyConstant_pullback_congr hset h₀.symm hF
    · have hz : IsZero (S.solutionCohomology M i) := by
        refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ i).mapIso hS)
        rcases lt_or_gt_of_ne hi with h | h
        · exact DerivedCategory.isZero_of_isGE _ 0 i h
        · exact DerivedCategory.isZero_of_isLE _ 0 i h
      have hc : IsZero ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj 0) :=
        Functor.map_isZero (presheafToSheaf _ _) (Functor.isZero _ fun _ ↦ isZero_zero _)
      exact isLocallyConstant_of_iso_constantSheaf
        ((TopCat.Sheaf.pullback _ _).mapIso (hz.iso hc) ≪≫ (constantSheafPullbackIso _).app 0)
  · refine Z.isClosed.closure_subset_iff.2 (Set.singleton_subset_iff.2 ?_)
    by_contra hxZ
    obtain ⟨V, hxV, hV⟩ := exists_isConstant_pullback (𝟙 X)
      (isLocallyConstant_pullback_congr rfl h₀ (hZ.2.2.2 0))
      ⟨(Z : Set X)ᶜ, Z.isClosed.isOpen_compl⟩ (fun _ ht => ⟨by rw [hY]; trivial, ht⟩) x₀ hxZ
    rw [Category.comp_id] at hV
    obtain ⟨B, ⟨e⟩⟩ := hV.mem_essImage
    exact hx₀ V hxV (Sheaf.isConstant_of_iso _ (sheafRestrictIsoPullback V F ≪≫ e.symm))

/-- The locally-constant clause at work: if some `ℋ^i(S(M))` is not locally constant on
`Y ∖ Sing Y`, then `Sing Y ⊊ sing(M)` (`sing(M)` is itself a singular support,
`isSingularSupport_singularSupport`).
Catalogue: rt-def-singular-support-regular-holonomic-complex. -/
theorem singularLocus_lt_singularSupport
    (i : ℤ) (hi : ¬ TopCat.Sheaf.IsLocallyConstant ((TopCat.Sheaf.pullback (ModuleCat.{u} k)
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of ↥((S.support M : Set X) \ (S.singularLocus (S.support M) : Set X)) ⟶ X)).obj
          (S.solutionCohomology M i))) :
    S.singularLocus (S.support M) < S.singularSupport M := by
  refine lt_of_le_of_ne (singularLocus_le_singularSupport S M) fun heq => hi ?_
  have h' := (isSingularSupport_singularSupport S M).2.2.2 i
  rw [← heq] at h'
  exact h'

/-- `sing(M)` is nowhere dense in `Y = supp M` (constructibility of `S(M)`).
Catalogue: rt-def-singular-support-regular-holonomic-complex. -/
theorem closure_sdiff_singularSupport :
    closure ((S.support M : Set X) \ S.singularSupport M) = S.support M := by
  obtain ⟨Z, hA, h₁, h₂, h₃, h₄⟩ := S.constructible M
  have hZ : S.singularSupport M ≤ Z := sInf_le ⟨hA, h₁, h₂, h₄⟩
  refine subset_antisymm
    ((closure_mono Set.sdiff_subset).trans (S.support M).isClosed.closure_subset) ?_
  calc (S.support M : Set X) = closure ((S.support M : Set X) \ Z) := h₃.symm
    _ ⊆ _ := closure_mono (Set.sdiff_subset_sdiff_right (SetLike.coe_subset_coe.2 hZ))

/-- `dim sing(M) < dim Y` when `Y = supp M ≠ ∅`.
Catalogue: rt-def-singular-support-regular-holonomic-complex. -/
theorem dimension_singularSupport_lt (hY : S.support M ≠ ⊥) :
    S.dimension (S.singularSupport M) < S.dimension (S.support M) :=
  S.dimension_lt _ _ (S.analytic_support M) (analytic_singularSupport S M)
    (singularSupport_le_support S M) (closure_sdiff_singularSupport S M) hY

/-- A nonempty closed analytic subset has a finite dimension. -/
lemma dimension_ne_bot {Y : Closeds X} (hA : S.analytic Y) (hY : Y ≠ ⊥) : S.dimension Y ≠ ⊥ :=
  ne_bot_of_gt (S.dimension_lt Y ⊥ hA S.analytic_bot bot_le
    (by simp only [Closeds.coe_bot, Set.sdiff_empty, Y.isClosed.closure_eq]) hY)

/-- Every stratum `Z_l` of the singular filtration is closed analytic.
Catalogue: rt-con-singular-stratification-holonomic-complex. -/
theorem analytic_singularFiltration : ∀ l, S.analytic (S.singularFiltration M l)
  | 0 => S.analytic_support M
  | _ + 1 => analytic_singularSupport S _

/-- `Z₁ = sing(M)`: the filtration starts where Mebkhout's does, since `RΓ_[supp M](M) ≅ M`.
Catalogue: rt-con-singular-stratification-holonomic-complex. -/
theorem singularFiltration_one : S.singularFiltration M 1 = S.singularSupport M := by
  exact singularSupport_congr S (@asIso _ _ _ _ ((S.localCohomologyι (S.support M)).app M)
    (S.isIso_localCohomologyι _ (S.analytic_support M) M le_rfl))

/-- `Z_{l+1} ⊆ supp RΓ_[Z_l](M)`.
Catalogue: rt-con-singular-stratification-holonomic-complex. -/
theorem singularFiltration_succ_le (l : ℕ) :
    S.singularFiltration M (l + 1) ≤
      S.support ((S.localCohomology (S.singularFiltration M l)).obj M) :=
  singularSupport_le_support S _

/-- The singular filtration decreases: `Z_{l+1} ⊆ Z_l`.
Catalogue: rt-con-singular-stratification-holonomic-complex. -/
theorem singularFiltration_antitone : Antitone (S.singularFiltration M) :=
  antitone_nat_of_succ_le fun l =>
    (singularFiltration_succ_le S M l).trans
      (S.support_localCohomology_le _ (analytic_singularFiltration S M l) _)

/-- The singular filtration is a filtration of `Y = supp M`: `Z_l ⊆ Y`.
Catalogue: rt-con-singular-stratification-holonomic-complex. -/
theorem singularFiltration_le_support (l : ℕ) : S.singularFiltration M l ≤ S.support M :=
  singularFiltration_antitone S M (Nat.zero_le l)

/-- If `RΓ_[Z_l](M)` has locally constant solutions off the singular locus of its support, the
next stratum is that singular locus.
Catalogue: rt-con-singular-stratification-holonomic-complex. -/
theorem singularFiltration_succ_eq (l : ℕ)
    (h : S.IsSingularSupport ((S.localCohomology (S.singularFiltration M l)).obj M)
      (S.singularLocus (S.support ((S.localCohomology (S.singularFiltration M l)).obj M)))) :
    S.singularFiltration M (l + 1) =
      S.singularLocus (S.support ((S.localCohomology (S.singularFiltration M l)).obj M)) :=
  singularSupport_eq_singularLocus S _ h

/-- While `Z_{l+1} ≠ ∅`, the dimension drops: `dim Z_{l+1} < dim Z_l`.
Catalogue: rt-con-singular-stratification-holonomic-complex. -/
theorem singularFiltration_dimension_lt (l : ℕ) (h : S.singularFiltration M (l + 1) ≠ ⊥) :
    S.singularFiltration M l ≠ ⊥ ∧
      S.dimension (S.singularFiltration M (l + 1)) < S.dimension (S.singularFiltration M l) := by
  have hle : S.support ((S.localCohomology (S.singularFiltration M l)).obj M) ≤
      S.singularFiltration M l :=
    S.support_localCohomology_le _ (analytic_singularFiltration S M l) _
  have hN : S.support ((S.localCohomology (S.singularFiltration M l)).obj M) ≠ ⊥ :=
    fun h0 => h (singularSupport_eq_bot S _ h0)
  exact ⟨fun h0 => hN (eq_bot_iff.2 (h0 ▸ hle)),
    (dimension_singularSupport_lt S _ hN).trans_le (S.dimension_mono hle)⟩

/-- The filtration is finite: `Z_l = ∅` for `l > dim Y`.
Catalogue: rt-con-singular-stratification-holonomic-complex. -/
theorem singularFiltration_eventually_bot :
    ∃ N : ℕ, ∀ l, N < l → S.singularFiltration M l = ⊥ := by
  have key : ∀ l, S.singularFiltration M l ≠ ⊥ →
      (S.dimension (S.singularFiltration M l)).unbotD 0 + l ≤
        (S.dimension (S.support M)).unbotD 0 := by
    intro l
    induction l with
    | zero => intro _; simp only [SolutionData.singularFiltration, add_zero, Std.le_refl]
    | succ l ih =>
      intro h
      obtain ⟨h₀, hlt⟩ := singularFiltration_dimension_lt S M l h
      have h' := ih h₀
      obtain ⟨a, ha⟩ :=
        WithBot.ne_bot_iff_exists.1 (dimension_ne_bot S (analytic_singularFiltration S M _) h)
      obtain ⟨b, hb⟩ :=
        WithBot.ne_bot_iff_exists.1 (dimension_ne_bot S (analytic_singularFiltration S M _) h₀)
      rw [← ha, ← hb, WithBot.coe_lt_coe] at hlt
      rw [← hb, WithBot.unbotD_coe] at h'
      rw [← ha, WithBot.unbotD_coe]
      omega
  exact ⟨(S.dimension (S.support M)).unbotD 0, fun l hl => by_contra fun h => by
    have := key l h
    omega⟩

/-- The dévissage triangle is distinguished.
Catalogue: rt-con-d-vissage-triangle-regular-holonomic-complex-along-singular-. -/
theorem devissageTriangle_distinguished : S.devissageTriangle M ∈ distTriang 𝒟 :=
  S.localization_distinguished _ (analytic_singularSupport S M) _

/-- Its third vertex is the localisation `RΓ_[X|Z](M)` along `Z = sing(M)`.
Catalogue: rt-con-d-vissage-triangle-regular-holonomic-complex-along-singular-. -/
theorem devissageTriangle_obj₃ :
    (S.devissageTriangle M).obj₃ = (S.localization (S.singularSupport M)).obj M :=
  rfl

/-- The first vertex `RΓ_[Z](M)` is supported in the singular support `Z = sing(M)`.
Catalogue: rt-con-d-vissage-triangle-regular-holonomic-complex-along-singular-. -/
theorem support_devissageTriangle_obj₁_le :
    S.support (S.devissageTriangle M).obj₁ ≤ S.singularSupport M :=
  S.support_localCohomology_le _ (analytic_singularSupport S M) _

/-- If `RΓ_[sing M](M) = 0`, then `M → M'` is an isomorphism.
Catalogue: rt-con-d-vissage-triangle-regular-holonomic-complex-along-singular-. -/
theorem isIso_devissageTriangle_mor₂ (h : IsZero (S.devissageTriangle M).obj₁) :
    IsIso (S.devissageTriangle M).mor₂ :=
  (Triangle.isZero₁_iff_isIso₂ _ (devissageTriangle_distinguished S M)).1 h

/-- If `M` is supported in `sing(M)` (e.g. `supp M = Sing(supp M)`), the localisation vanishes.
Catalogue: rt-con-d-vissage-triangle-regular-holonomic-complex-along-singular-. -/
theorem isZero_devissageTriangle_obj₃ (h : S.support M ≤ S.singularSupport M) :
    IsZero (S.devissageTriangle M).obj₃ :=
  (Triangle.isZero₃_iff_isIso₁ _ (devissageTriangle_distinguished S M)).2
    (S.isIso_localCohomologyι _ (analytic_singularSupport S M) _ h)

end Mebkhout

section ZeroSolution

open ZeroObject

variable (C D : Type*) [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category D] [HasZeroObject D]
  [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A triangle whose three objects are zero is distinguished. -/
theorem distinguished_of_isZero_obj (T : Triangle D) (h₁ : IsZero T.obj₁) (h₂ : IsZero T.obj₂)
    (h₃ : IsZero T.obj₃) : T ∈ distTriang D :=
  isomorphic_distinguished _ (contractible_distinguished (0 : D)) _
    (Triangle.isoMk _ _ (h₁.iso (isZero_zero D)) (h₂.iso (isZero_zero D))
      (h₃.iso (isZero_zero D)) (h₁.eq_of_src _ _) (h₂.eq_of_src _ _) (h₃.eq_of_src _ _))

/-- The cohomology of a zero complex is zero. -/
lemma isZero_homologyFunctor_obj_zero {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
    (i : ℤ) : IsZero ((DerivedCategory.homologyFunctor A i).obj 0) :=
  have := DerivedCategory.TStructure.t.isGE_of_isZero (isZero_zero (DerivedCategory A)) (i + 1)
  DerivedCategory.isZero_of_isGE _ (i + 1) i (by omega)

/-- The zero solution functor `M ↦ 0` of the degenerate models. -/
def zeroSolution : C ⥤ D := (Functor.const C).obj 0

/-- The zero solution functor commutes with the shifts. -/
instance : (zeroSolution C D).CommShift ℤ where
  commShiftIso a := NatIso.ofComponents
    (fun _ => (isZero_zero D).iso ((shiftFunctor D a).map_isZero (isZero_zero D)))
    (fun _ => (isZero_zero D).eq_of_src _ _)
  commShiftIso_zero := by ext; exact (isZero_zero D).eq_of_src _ _
  commShiftIso_add _ _ := by ext; exact (isZero_zero D).eq_of_src _ _

/-- The zero solution functor is triangulated. -/
instance : (zeroSolution C D).IsTriangulated where
  map_distinguished _ _ :=
    distinguished_of_isZero_obj D _ (isZero_zero D) (isZero_zero D) (isZero_zero D)

end ZeroSolution

section EmptyModel

open Pretriangulated.Opposite ZeroObject

/-- The empty space, the underlying space of the empty complex manifold. -/
abbrev emptySpace : TopCat.{0} := TopCat.of PEmpty

instance : HasDerivedCategory (Sheaf (Opens.grothendieckTopology emptySpace) (ModuleCat.{0} ℚ)) :=
  HasDerivedCategory.standard _

/-- The carrier of the empty model, `D(Sh(∅, ℚ))ᵒᵖ`. -/
abbrev EmptyComplexes : Type 1 :=
  (DerivedCategory (Sheaf (Opens.grothendieckTopology emptySpace) (ModuleCat.{0} ℚ)))ᵒᵖ

/-- `∅` is the only closed subset of the empty space. -/
lemma closeds_emptySpace_eq_bot (Y : Closeds emptySpace) : Y = ⊥ :=
  Closeds.ext (Set.ext fun x => (x : PEmpty).elim)

/-- Degenerate: Mebkhout's data on the empty manifold (`S = 0`, every support empty,
`RΓ_[∅] = 𝟭`, `RΓ_[X|∅] = 0`). -/
def emptySolutionData : SolutionData EmptyComplexes emptySpace ℚ where
  solution := zeroSolution _ _
  solutionCommShift := inferInstance
  solution_isTriangulated := inferInstance
  support _ := ⊥
  support_congr _ := rfl
  solution_vanishing _ i := Functor.map_isZero _
    (isZero_homologyFunctor_obj_zero (A := Sheaf (Opens.grothendieckTopology _) (ModuleCat ℚ)) i)
  singularLocus := id
  analytic _ := True
  analytic_bot := trivial
  analytic_top := trivial
  analytic_support _ := trivial
  analytic_singularLocus _ _ := trivial
  analytic_closure_singleton _ := trivial
  analytic_sup _ _ _ _ := trivial
  analytic_sInf _ _ := trivial
  singularLocus_le _ _ := le_rfl
  closure_sdiff_singularLocus _ _ := Set.ext fun x => (x : PEmpty).elim
  dimension _ := ⊥
  dimension_mono _ _ _ := le_rfl
  dimension_lt Y _ _ _ _ _ hY := absurd (closeds_emptySpace_eq_bot Y) hY
  constructible _ := ⟨⊥, trivial, le_rfl, le_rfl, Set.ext fun x => (x : PEmpty).elim,
    fun _ x => (x.1 : PEmpty).elim⟩
  localCohomology _ := 𝟭 _
  localCohomologyCommShift _ := inferInstance
  localCohomology_isTriangulated _ := inferInstance
  localCohomologyι _ := 𝟙 _
  support_localCohomology_le _ _ _ := bot_le
  isIso_localCohomologyι _ _ _ _ := by dsimp; infer_instance
  localization _ := (Functor.const _).obj 0
  localizationπ _ := { app := fun _ => 0 }
  localizationδ _ := { app := fun _ => 0 }
  localization_distinguished _ _ M := Pretriangulated.contractible_distinguished M

end EmptyModel

section LineModel

open Pretriangulated.Opposite ZeroObject

/-- `ℂ`, the underlying space of the complex line. -/
abbrev complexLine : TopCat.{0} := TopCat.of ℂ

instance :
    HasDerivedCategory (Sheaf (Opens.grothendieckTopology complexLine) (ModuleCat.{0} ℚ)) :=
  HasDerivedCategory.standard _

/-- The carrier of the line model, `D(Sh(ℂ, ℚ))ᵒᵖ`. -/
abbrev LineComplexes : Type 1 :=
  (DerivedCategory (Sheaf (Opens.grothendieckTopology complexLine) (ModuleCat.{0} ℚ)))ᵒᵖ

/-- The closed analytic subsets of the line model: the finite sets and `ℂ`. -/
def lineAnalytic (Z : Closeds complexLine) : Prop := (Z : Set complexLine).Finite ∨ Z = ⊤

open Classical in
/-- The dimension of the line model: `⊥` for `∅`, `0` for a nonempty finite set, `1`
for an infinite closed set. -/
def lineDimension (Z : Closeds complexLine) : WithBot ℕ :=
  if Z = ⊥ then ⊥ else if (Z : Set complexLine).Finite then 0 else 1

/-- `ℂ` is not finite. -/
lemma not_finite_univ_complexLine : ¬ ((⊤ : Closeds complexLine) : Set complexLine).Finite :=
  fun h => Set.infinite_univ (α := ℂ) h

/-- A closed set minus `∅` is dense in itself. -/
lemma closure_sdiff_bot_line (Y : Closeds complexLine) :
    closure ((Y : Set complexLine) \ ((⊥ : Closeds complexLine) : Set complexLine)) = Y := by
  rw [Closeds.coe_bot, Set.sdiff_empty, Y.isClosed.closure_eq]

/-- The dimension of the line model is monotone. -/
lemma lineDimension_mono : Monotone lineDimension := fun Y Z h => by
  have hs : (Y : Set complexLine) ⊆ Z := SetLike.coe_subset_coe.2 h
  unfold lineDimension
  by_cases hY : Y = ⊥
  · rw [if_pos hY]
    exact bot_le
  rw [if_neg hY, if_neg fun hZ : Z = ⊥ => hY (le_bot_iff.1 (hZ ▸ h))]
  by_cases hYf : (Y : Set complexLine).Finite
  · rw [if_pos hYf]
    split_ifs
    · exact le_rfl
    · exact WithBot.coe_le_coe.2 (Nat.zero_le 1)
  · rw [if_neg hYf, if_neg fun hZf => hYf (hZf.subset hs)]

/-- On the line model a nowhere dense closed analytic subset of a nonempty closed analytic
`Y` has smaller dimension. -/
lemma lineDimension_lt (Y Z : Closeds complexLine) (hY' : lineAnalytic Y)
    (hZ' : lineAnalytic Z) (hZY : Z ≤ Y) (hZ : closure ((Y : Set complexLine) \ Z) = Y)
    (hY : Y ≠ ⊥) : lineDimension Z < lineDimension Y := by
  unfold lineDimension
  rw [if_neg hY]
  rcases hY' with hYf | rfl
  · have hZb : Z = ⊥ := by
      rw [(hYf.sdiff (t := (Z : Set complexLine))).isClosed.closure_eq] at hZ
      refine Closeds.ext (Set.eq_empty_of_forall_notMem fun x hx => ?_)
      have hxY : x ∈ (Y : Set complexLine) := SetLike.coe_subset_coe.2 hZY hx
      rw [← hZ] at hxY
      exact hxY.2 hx
    rw [if_pos hYf, if_pos hZb]
    exact WithBot.bot_lt_coe 0
  · rw [if_neg not_finite_univ_complexLine]
    rcases hZ' with hZf | rfl
    · split_ifs
      · exact WithBot.bot_lt_coe 1
      · exact WithBot.coe_lt_coe.2 Nat.one_pos
    · rw [Closeds.coe_top, Set.sdiff_self, closure_empty] at hZ
      exact absurd hZ Set.empty_ne_univ

/-- Degenerate: Mebkhout's data on `X = ℂ` with the finite sets and `ℂ` as closed analytic
subsets, `S = 0` on `𝒟 = D(Sh(ℂ, ℚ))ᵒᵖ` (so `S(M)` vanishes off the empty support), every support
empty, `Sing = ∅`, `RΓ_[Z] = 𝟭`, `RΓ_[X|Z] = 0`. It shows that the structure is not empty on
`X = ℂ`; it exercises neither a nonempty support nor a nonempty singular support. -/
def lineSolutionData : SolutionData LineComplexes complexLine ℚ where
  solution := zeroSolution _ _
  solutionCommShift := inferInstance
  solution_isTriangulated := inferInstance
  support _ := ⊥
  support_congr _ := rfl
  solution_vanishing _ i := Functor.map_isZero _
    (isZero_homologyFunctor_obj_zero (A := Sheaf (Opens.grothendieckTopology _) (ModuleCat ℚ)) i)
  singularLocus _ := ⊥
  analytic := lineAnalytic
  analytic_bot := Or.inl (by rw [Closeds.coe_bot]; exact Set.finite_empty)
  analytic_top := Or.inr rfl
  analytic_support _ := Or.inl (by rw [Closeds.coe_bot]; exact Set.finite_empty)
  analytic_singularLocus _ _ := Or.inl (by rw [Closeds.coe_bot]; exact Set.finite_empty)
  analytic_closure_singleton x := Or.inl (by
    rw [Closeds.coe_closure, closure_singleton]
    exact Set.finite_singleton x)
  analytic_sup Y Z hY hZ := by
    rcases hY with hY | rfl
    · rcases hZ with hZ | rfl
      · exact Or.inl (by rw [Closeds.coe_sup]; exact hY.union hZ)
      · exact Or.inr (sup_top_eq Y)
    · exact Or.inr (top_sup_eq Z)
  analytic_sInf s hs := by
    by_cases h : ∃ Z ∈ s, (Z : Set complexLine).Finite
    · obtain ⟨Z, hZs, hZf⟩ := h
      exact Or.inl (hZf.subset (SetLike.coe_subset_coe.2 (sInf_le hZs)))
    · exact Or.inr (sInf_eq_top.2 fun Z hZ => (hs Z hZ).resolve_left fun hf => h ⟨Z, hZ, hf⟩)
  singularLocus_le _ _ := bot_le
  closure_sdiff_singularLocus Y _ := closure_sdiff_bot_line Y
  dimension := lineDimension
  dimension_mono := lineDimension_mono
  dimension_lt := lineDimension_lt
  constructible _ := ⟨⊥, Or.inl (by rw [Closeds.coe_bot]; exact Set.finite_empty), le_rfl, le_rfl,
    closure_sdiff_bot_line ⊥, fun _ x => absurd x.2.1
      (by simp only [Closeds.coe_bot, Set.mem_empty_iff_false, not_false_eq_true])⟩
  localCohomology _ := 𝟭 _
  localCohomologyCommShift _ := inferInstance
  localCohomology_isTriangulated _ := inferInstance
  localCohomologyι _ := 𝟙 _
  support_localCohomology_le _ _ _ := bot_le
  isIso_localCohomologyι _ _ _ _ := by dsimp; infer_instance
  localization _ := (Functor.const _).obj 0
  localizationπ _ := { app := fun _ => 0 }
  localizationδ _ := { app := fun _ => 0 }
  localization_distinguished _ _ M := Pretriangulated.contractible_distinguished M

/-- Degenerate: `SolutionData` is inhabited on `X = ℂ`, the setting of Mebkhout's examples
(`O_X`, `O_X(*0)`), now that its laws are stated for closed analytic subsets only. -/
theorem nonempty_solutionData_complex :
    Nonempty (SolutionData LineComplexes (TopCat.of ℂ) ℚ) :=
  ⟨lineSolutionData⟩

end LineModel

end DModule.RegularSanity

import Canon.FieldTheory.Galois.Cohomology
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsSepClosed

open CategoryTheory

namespace GaloisCohomologySanity

/-- A finite separable normal extension is Galois, and so is a separable closure (an infinite
extension in general): Mathlib's `IsGalois` carries no finiteness hypothesis.
Catalogue: nt-def-galois-extension. -/
theorem isGalois_finite_and_sepClosure :
    (∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
        [Algebra.IsSeparable K L] [Normal K L], IsGalois K L) ∧
      ∀ (K Ks : Type) [Field K] [Field Ks] [Algebra K Ks] [IsSepClosure K Ks], IsGalois K Ks := by
  refine ⟨?_, ?_⟩ <;> intros <;> exact isGalois_iff.2 ⟨inferInstance, inferInstance⟩

/-- `Gal(K/k)` of a Galois extension is a profinite group isomorphic, in `ProfiniteGrp`, to the
projective limit of the finite groups `Gal(L/k)`, `L/k` finite Galois.
Catalogue: nt-def-profinite-group. -/
theorem profiniteGalGrp_iso_limit (k K : Type) [Field k] [Field K] [Algebra k K]
    [IsGalois k K] :
    Nonempty (InfiniteGalois.profiniteGalGrp k K ≅
      ProfiniteGrp.limit (InfiniteGalois.asProfiniteGaloisGroupFunctor k K)) :=
  ⟨InfiniteGalois.profiniteGalGrpIsoLimit k K⟩

/-- A chain `A₀ ⊆ A₁ ⊆ ⋯` of subgroups of an abelian group, with the inclusions, is a direct
system over `(ℕ, ≤)`.
Catalogue: nt-def-direct-system. -/
theorem directedSystem_inclusion_chain {M : Type} [AddCommGroup M] (A : ℕ → AddSubgroup M)
    (hA : Monotone A) :
    DirectedSystem (fun n => A n) (fun _ _ h => AddSubgroup.inclusion (hA h)) :=
  ⟨by intros; rfl, by intros; rfl⟩

/-- The direct limit of a chain of subgroup inclusions contains a copy of each member, compatibly
with the transition maps: `A_i → lim→ A_n` is injective and `α_j ∘ α_{ji} = α_i`.
Catalogue: nt-con-direct-limit. -/
theorem directLimit_inclusion_chain {M : Type} [AddCommGroup M] (A : ℕ → AddSubgroup M)
    (hA : Monotone A) (i : ℕ) :
    have := directedSystem_inclusion_chain A hA
    Function.Injective (fun x : A i =>
      (⟦⟨i, x⟩⟧ : DirectLimit (fun n => A n) fun _ _ h => AddSubgroup.inclusion (hA h))) ∧
    ∀ j (h : i ≤ j) (x : A i),
      (⟦⟨j, AddSubgroup.inclusion (hA h) x⟩⟧ :
        DirectLimit (fun n => A n) fun _ _ h => AddSubgroup.inclusion (hA h)) = ⟦⟨i, x⟩⟧ :=
  have := directedSystem_inclusion_chain A hA
  ⟨DirectLimit.mk_injective (f := fun _ _ h => AddSubgroup.inclusion (hA h))
      (fun _ _ h => AddSubgroup.inclusion_injective (hA h)) i,
    fun j h x => DirectLimit.mk_apply (f := fun _ _ h => AddSubgroup.inclusion (hA h)) i j x h⟩

section Discrete

variable {k G : Type} [CommRing k] [Group G] [TopologicalSpace G]

/-- If every element of a `G`-module is fixed by an open subgroup (e.g. `G` acts through a finite
quotient `G/N`, `N` open), the module is discrete.
Catalogue: nt-def-continuous-cohomology-of-a-profinite-group-with-discrete-coe. -/
theorem isDiscrete_of_openSubgroup [IsTopologicalGroup G] (A : Rep.{0} k G)
    (h : ∀ a : A, ∃ H : OpenSubgroup G, ∀ g ∈ H, A.ρ g a = a) : A.IsDiscrete := by
  let _ : TopologicalSpace A := ⊥
  have _ : DiscreteTopology A := ⟨rfl⟩
  show Continuous fun p : G × A => A.ρ p.1 p.2
  refine continuous_prod_of_discrete_right.2 fun a => continuous_discrete_rng.2 fun b =>
    isOpen_iff_forall_mem_open.2 fun g₀ hg₀ => ?_
  obtain ⟨H, hH⟩ := h a
  refine ⟨(fun g => g₀⁻¹ * g) ⁻¹' (H : Set G), fun g hg => ?_,
    H.isOpen.preimage (continuous_const.mul continuous_id), by simp⟩
  have hg₀' : A.ρ g₀ a = b := hg₀
  change A.ρ g a = b
  calc A.ρ g a = A.ρ (g₀ * (g₀⁻¹ * g)) a := by rw [mul_inv_cancel_left]
    _ = A.ρ g₀ (A.ρ (g₀⁻¹ * g) a) := by rw [map_mul, Module.End.mul_apply]
    _ = b := by rw [hH _ hg, hg₀']

/-- In a discrete `G`-module the stabiliser of every element is open.
Catalogue: nt-def-continuous-cohomology-of-a-profinite-group-with-discrete-coe. -/
theorem isOpen_stabilizer_of_isDiscrete (A : Rep.{0} k G) (hA : A.IsDiscrete) (a : A) :
    IsOpen {g : G | A.ρ g a = a} := by
  let _ : TopologicalSpace A := ⊥
  have _ : DiscreteTopology A := ⟨rfl⟩
  have hc : Continuous fun p : G × A => A.ρ p.1 p.2 := hA
  exact (hc.comp (continuous_id.prodMk continuous_const)).isOpen_preimage {a} (isOpen_discrete _)

/-- For `G` with the discrete topology (a finite group, say) every `G`-module is discrete.
Catalogue: nt-def-continuous-cohomology-of-a-profinite-group-with-discrete-coe. -/
theorem isDiscrete_of_discreteTopology [DiscreteTopology G] (A : Rep.{0} k G) : A.IsDiscrete := by
  let _ : TopologicalSpace A := ⊥
  have _ : DiscreteTopology A := ⟨rfl⟩
  exact continuous_of_discreteTopology

end Discrete

/-- The regular representation `ℤ[G]` of the infinite profinite group `G = ∏_ℕ {±1}` is not a
discrete `G`-module: the stabiliser of `[1]` is `{1}`, which is not open.
Catalogue: nt-def-continuous-cohomology-of-a-profinite-group-with-discrete-coe. -/
theorem not_isDiscrete_leftRegular : ¬ (Rep.leftRegular ℤ (ℕ → ℤˣ)).IsDiscrete := by
  intro h
  have ho := isOpen_stabilizer_of_isDiscrete _ h
    (MonoidAlgebra.single (1 : ℕ → ℤˣ) (1 : ℤ) : Rep.leftRegular ℤ (ℕ → ℤˣ))
  have hs : {g : ℕ → ℤˣ | (Rep.leftRegular ℤ (ℕ → ℤˣ)).ρ g
      (MonoidAlgebra.single (1 : ℕ → ℤˣ) (1 : ℤ) : Rep.leftRegular ℤ (ℕ → ℤˣ)) =
      (MonoidAlgebra.single (1 : ℕ → ℤˣ) (1 : ℤ) : Rep.leftRegular ℤ (ℕ → ℤˣ))} = {1} := by
    ext g
    simp [Representation.ofMulAction_single, MonoidAlgebra.single_inj]
  rw [hs] at ho
  have := discreteTopology_iff_isOpen_singleton_one.2 ho
  have _ : Infinite (ℕ → ℤˣ) := Infinite.of_injective
    (fun n i => if i = n then (-1 : ℤˣ) else 1) (by
      intro n m hnm
      by_contra hne
      have := congrFun hnm n
      simp [hne, Units.ext_iff] at this)
  have := finite_of_compact_of_discrete (X := ℕ → ℤˣ)
  exact not_finite (ℕ → ℤˣ)

/-- `Mod_G` contains modules with non-trivial action: `ℤ[{±1}]` with the regular action.
Catalogue: nt-def-continuous-cohomology-of-a-profinite-group-with-discrete-coe. -/
theorem exists_discreteRep_nontrivial_action :
    ∃ M : DiscreteRep ℤ ℤˣ, ∃ g a, M.obj.ρ g a ≠ a :=
  ⟨⟨Rep.leftRegular ℤ ℤˣ, isDiscrete_of_discreteTopology _⟩, -1,
    (MonoidAlgebra.single (1 : ℤˣ) (1 : ℤ) : Rep.leftRegular ℤ ℤˣ), by
    simp [Representation.ofMulAction_single, MonoidAlgebra.single_inj]⟩

/-- Continuous cohomology of a trivial group in degree `0` is `H⁰ = M`, non-zero for `M ≠ 0`.
(Helper for `cohomology_trivial_zero_nontrivial`.) -/
theorem nontrivial_inhomogeneousCohomology_zero {k G : Type} [CommRing k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Subsingleton G] (A : Rep.{0} k G)
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul k A] [Nontrivial A]
    (hA : Continuous fun p : G × A => A.ρ p.1 p.2) :
    Nontrivial (ContinuousCohomology.inhomogeneousCohomology A hA 0) := by
  have hρ : ∀ (g : G) (x : A), A.ρ g x = x := fun g x => by
    rw [Subsingleton.elim g 1, map_one, Module.End.one_apply]
  let K := ContinuousCohomology.inhomogeneousCochains A hA
  have hd : K.d 0 1 = 0 := by
    ext f : 2
    change C(Fin 0 → G, A) at f
    refine ContinuousMap.ext fun g => ?_
    change (_root_.inhomogeneousCochains.d A 0).hom (⇑f) g = 0
    rw [_root_.inhomogeneousCochains.d_hom_apply]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hρ, add_zero]
    rw [Subsingleton.elim (Fin.contractNth _ _ g) (fun i => g i.succ)]
    simp
  have e : K.homology 0 ≅ K.X 0 :=
    (asIso (K.homologyπ 0)).symm ≪≫ K.iCyclesIso 0 1 (by simp) hd
  exact e.toLinearEquiv.toEquiv.nontrivial (β := C(Fin 0 → G, A))

/-- `H⁰(1, ℤ) ≠ 0`: the degree-`0` continuous cohomology of the trivial group with coefficients in
the trivial discrete module `ℤ` is non-zero (it is `ℤ`).
Catalogue: nt-def-continuous-cohomology-of-a-profinite-group-with-discrete-coe. -/
theorem cohomology_trivial_zero_nontrivial :
    Nontrivial (DiscreteRep.cohomology
      (⟨Rep.trivial ℤ Unit ℤ, isDiscrete_of_discreteTopology _⟩ : DiscreteRep ℤ Unit) 0) := by
  let _ : TopologicalSpace (Rep.trivial ℤ Unit ℤ) := ⊥
  have _ : DiscreteTopology (Rep.trivial ℤ Unit ℤ) := ⟨rfl⟩
  have _ : ∀ [SMul ℤ (Rep.trivial ℤ Unit ℤ)], ContinuousConstSMul ℤ (Rep.trivial ℤ Unit ℤ) :=
    ⟨fun _ => continuous_of_discreteTopology⟩
  have _ : Nontrivial (Rep.trivial ℤ Unit ℤ) := inferInstanceAs (Nontrivial ℤ)
  exact nontrivial_inhomogeneousCohomology_zero _ _

/-- For a discretely topologised group every cochain is continuous, so continuous cohomology is
abstract group cohomology in every degree.
(Helper for `cohomology_iso_groupCohomology_of_discreteTopology` and
`galoisH2_iso_groupCohomology`.) -/
theorem nonempty_inhomogeneousCohomology_iso_of_discreteTopology {k G : Type} [CommRing k]
    [Group G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] (A : Rep.{0} k G)
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul k A]
    (hA : Continuous fun p : G × A => A.ρ p.1 p.2) (n : ℕ) :
    Nonempty (ContinuousCohomology.inhomogeneousCohomology A hA n ≅ groupCohomology A n) := by
  let e : ContinuousCohomology.inhomogeneousCochains A hA ≅
      groupCohomology.inhomogeneousCochains A :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n => LinearEquiv.toModuleIso
        { toFun := fun f : C(Fin n → G, A) => (f : (Fin n → G) → A)
          invFun := fun f => ⟨f, continuous_of_discreteTopology⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
      (by
        rintro i _ rfl
        ext f : 2
        simp only [ContinuousCohomology.inhomogeneousCochains, CochainComplex.of_d]
        rfl)
  exact ⟨(HomologicalComplex.homologyFunctor _ _ n).mapIso e⟩

/-- For a group `G` with the discrete topology (a finite group, say), `Hⁿ(G, M)` of a discrete
`G`-module is the abstract group cohomology `Hⁿ(G, M)` (Mathlib's `groupCohomology`), in every
degree `n`.
Catalogue: nt-def-continuous-cohomology-of-a-profinite-group-with-discrete-coe. -/
theorem cohomology_iso_groupCohomology_of_discreteTopology {k G : Type} [CommRing k] [Group G]
    [TopologicalSpace G] [DiscreteTopology G] (M : DiscreteRep k G) (n : ℕ) :
    Nonempty (DiscreteRep.cohomology M n ≅ groupCohomology M.obj n) := by
  let _ : TopologicalSpace M.obj := ⊥
  have _ : DiscreteTopology M.obj := ⟨rfl⟩
  have _ : ContinuousConstSMul k M.obj := ⟨fun _ => continuous_of_discreteTopology⟩
  exact nonempty_inhomogeneousCohomology_iso_of_discreteTopology _ _ n

/-- The cyclic group `C₂` with the indiscrete topology (its only open sets are `∅` and `C₂`).
(Helper for `cohomology_indiscreteC2_one_subsingleton`.) -/
def IndiscreteC2 : Type := Multiplicative (ZMod 2)

instance : Group IndiscreteC2 := inferInstanceAs (Group (Multiplicative (ZMod 2)))

instance : TopologicalSpace IndiscreteC2 := ⊤

instance : IsTopologicalGroup IndiscreteC2 where
  continuous_mul := continuous_top
  continuous_inv := continuous_top

/-- A module with trivial action is discrete, whatever the topology of `G`.
(Helper for `cohomology_indiscreteC2_one_subsingleton`.) -/
theorem isDiscrete_trivial {k G : Type} [CommRing k] [Group G] [TopologicalSpace G] (V : Type)
    [AddCommGroup V] [Module k V] : (Rep.trivial k G V).IsDiscrete := by
  let _ : TopologicalSpace V := ⊥
  exact continuous_snd

/-- For `G` with the indiscrete topology and a trivial discrete module `A`, continuous cohomology
vanishes in degree `1`: a continuous cochain `G → A` is constant, and a constant `1`-cocycle
`c` satisfies `c = c + c`. (Helper for `cohomology_indiscreteC2_one_subsingleton`.) -/
theorem subsingleton_inhomogeneousCohomology_one_of_indiscrete {k G : Type} [CommRing k]
    [Group G] [TopologicalSpace G] [IndiscreteTopology G] [IsTopologicalGroup G]
    (A : Rep.{0} k G) [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A]
    [ContinuousConstSMul k A] (hA : Continuous fun p : G × A => A.ρ p.1 p.2)
    (hρ : ∀ (g : G) (x : A), A.ρ g x = x) :
    Subsingleton (ContinuousCohomology.inhomogeneousCohomology A hA 1) := by
  let K := ContinuousCohomology.inhomogeneousCochains A hA
  have hex : K.ExactAt 1 := by
    rw [HomologicalComplex.exactAt_iff' K 0 1 2 (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro (x₂ : C(Fin 1 → G, A)) hx
    refine ⟨0, ?_⟩
    obtain ⟨c, hc⟩ : ∃ c, ∀ g, x₂ g = c := by
      refine ⟨x₂ fun _ => 1, fun g => ?_⟩
      have hf : Continuous fun h : G => x₂ fun _ => h :=
        x₂.continuous.comp (continuous_pi fun _ => continuous_id)
      have hU := hf.isOpen_preimage {x₂ fun _ => 1} (isOpen_discrete _)
      rw [IndiscreteTopology.isOpen_iff] at hU
      rcases hU with hU | hU
      · exact absurd (Set.ext_iff.1 hU 1).1 (by simp)
      · have := Set.eq_univ_iff_forall.1 hU (g 0)
        rw [Set.mem_preimage, Set.mem_singleton_iff] at this
        rwa [show (fun _ : Fin 1 => g 0) = g from funext fun i => by rw [Subsingleton.elim i 0]]
          at this
    have h0 : (_root_.inhomogeneousCochains.d A 1).hom (⇑x₂) (fun _ => 1) = 0 :=
      congrArg (fun f : C(Fin 2 → G, A) => f fun _ => 1) hx
    rw [_root_.inhomogeneousCochains.d_hom_apply] at h0
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hρ, hc] at h0
    have hc0 : c = 0 := by simpa using h0
    rw [map_zero]
    refine (ContinuousMap.ext fun g => ?_ : (0 : C(Fin 1 → G, A)) = x₂)
    rw [hc, hc0, ContinuousMap.zero_apply]
  exact ModuleCat.isZero_iff_subsingleton.1 ((K.exactAt_iff_isZero_homology 1).1 hex)

/-- `H¹(C₂, ℤ/2) = 0` for `C₂` with the indiscrete topology, acting trivially on the discrete
module `ℤ/2`: the only continuous cochains `C₂ → ℤ/2` are constant. Continuity of the cochains is
what makes this vanish: the abstract `H¹(C₂, ℤ/2) = Hom(C₂, ℤ/2)` is `ℤ/2 ≠ 0`.
Catalogue: nt-def-continuous-cohomology-of-a-profinite-group-with-discrete-coe. -/
theorem cohomology_indiscreteC2_one_subsingleton :
    Subsingleton (DiscreteRep.cohomology
      (⟨Rep.trivial ℤ IndiscreteC2 (ZMod 2), isDiscrete_trivial _⟩ : DiscreteRep ℤ IndiscreteC2)
        1) := by
  let _ : TopologicalSpace (Rep.trivial ℤ IndiscreteC2 (ZMod 2)) := ⊥
  have _ : DiscreteTopology (Rep.trivial ℤ IndiscreteC2 (ZMod 2)) := ⟨rfl⟩
  have _ : ContinuousConstSMul ℤ (Rep.trivial ℤ IndiscreteC2 (ZMod 2)) :=
    ⟨fun _ => continuous_of_discreteTopology⟩
  have _ : IndiscreteTopology IndiscreteC2 := ⟨rfl⟩
  exact subsingleton_inhomogeneousCohomology_one_of_indiscrete _ _ fun _ _ => rfl

section DiscretePart

variable {k G : Type} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For a discrete `G`-module `A`, every element lies in `A^•`, i.e. `A^• = A`.
Catalogue: nt-con-the-discrete-module-functor-m-m-on-g-modules. -/
theorem mem_discretePart_of_isDiscrete (A : Rep.{0} k G) (hA : A.IsDiscrete) (a : A) :
    a ∈ A.discretePart := by
  show ∃ H : OpenSubgroup G, ∀ h ∈ H, A.ρ h a = a
  exact ⟨{ carrier := {g | A.ρ g a = a}
           mul_mem' := fun {x y} hx hy => by
             simp only [Set.mem_ofPred_eq, map_mul, Module.End.mul_apply] at hx hy ⊢
             rw [hy, hx]
           one_mem' := by simp
           inv_mem' := fun {x} hx => by
             simp only [Set.mem_ofPred_eq] at hx ⊢
             conv_lhs => rw [← hx]
             rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
           isOpen' := isOpen_stabilizer_of_isDiscrete A hA a }, fun h hh => hh⟩

/-- `M^•` is a discrete `G`-module for every `G`-module `M`, so `M ↦ M^•` lands in `Mod_G`.
Catalogue: nt-con-the-discrete-module-functor-m-m-on-g-modules. -/
theorem isDiscrete_discretePartFunctor_obj (A : Rep.{0} k G) :
    (Rep.discretePartFunctor.obj A).IsDiscrete :=
  isDiscrete_of_openSubgroup _ fun x => by
    obtain ⟨H, hH⟩ := x.2
    exact ⟨H, fun h hh => Subtype.ext (hH h hh)⟩

/-- The inclusion `M^• ⟶ M` is injective.
Catalogue: nt-con-the-discrete-module-functor-m-m-on-g-modules. -/
theorem discretePartι_app_injective (A : Rep.{0} k G) :
    Function.Injective (Rep.discretePartι.app A).hom :=
  Subtype.val_injective

/-- Milne's `Hom_G(M, N^•) = Hom_G(M, N)` for a discrete `G`-module `M`: composing with the
inclusion `N^• ⟶ N` is a bijection from maps `M ⟶ N^•` in `Mod_G` (the corestriction
`Rep.toDiscreteRep`) to `G`-maps `M ⟶ N`, i.e. `M ↦ M^•` is right adjoint to `Mod_G ⊆ M(G)`.
Catalogue: nt-con-the-discrete-module-functor-m-m-on-g-modules. -/
theorem toDiscreteRep_comp_discretePartι_bijective (M : DiscreteRep k G) (N : Rep.{0} k G) :
    Function.Bijective fun f : M ⟶ Rep.toDiscreteRep.obj N =>
      f.hom ≫ Rep.discretePartι.app N := by
  refine ⟨fun f f' h => ?_, fun f => ?_⟩
  · ext m
    exact Subtype.ext (ConcreteCategory.congr_hom h m)
  · refine ⟨ObjectProperty.homMk (ConcreteCategory.ofHom (C := Rep.{0} k G)
      (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
        (f.hom.toLinearMap.codRestrict N.discretePart.toSubmodule fun m => ?_)
        fun g m => Subtype.ext (Rep.hom_comm_apply f g m))), rfl⟩
    obtain ⟨H, hH⟩ := mem_discretePart_of_isDiscrete M.obj M.property m
    exact ⟨H, fun h hh => by
      change N.ρ h (f.hom m) = f.hom m
      rw [← Rep.hom_comm_apply, hH h hh]⟩

end DiscretePart

/-- `M^• ≠ M` in general: the regular module `ℤ[G]` of the infinite profinite group
`G = ∏_ℕ {±1}` has `ℤ[G]^• = 0`. An element fixed by an open subgroup `H` has an `H`-stable
support, while `H` has finite index in the infinite `G`, so is infinite.
Catalogue: nt-con-the-discrete-module-functor-m-m-on-g-modules. -/
theorem discretePart_leftRegular_eq_bot : (Rep.leftRegular ℤ (ℕ → ℤˣ)).discretePart = ⊥ := by
  have _ : Infinite (ℕ → ℤˣ) := Infinite.of_injective
    (fun n i => if i = n then (-1 : ℤˣ) else 1) (by
      intro n m hnm
      by_contra hne
      have := congrFun hnm n
      simp [hne, Units.ext_iff] at this)
  refine eq_bot_iff.2 fun x ⟨H, hH⟩ => ?_
  change x = 0
  by_contra hx
  obtain ⟨g, hg⟩ : ∃ g, x.coeff g ≠ 0 := by
    by_contra! h
    exact hx (MonoidAlgebra.coeff_injective (Finsupp.ext h))
  have hmem : ∀ h : H.toSubgroup, (h : ℕ → ℤˣ) * g ∈ x.coeff.support := fun h => by
    rw [Finsupp.mem_support_iff]
    have := congrArg (fun y : MonoidAlgebra ℤ (ℕ → ℤˣ) => y.coeff ((h : ℕ → ℤˣ) * g)) (hH h h.2)
    simp only [Representation.coeff_ofMulAction, smul_eq_mul, inv_mul_cancel_left] at this
    rwa [← this]
  have _ : Finite H.toSubgroup := Finite.of_injective (fun h => (⟨_, hmem h⟩ : x.coeff.support))
    fun a b hab => Subtype.ext (mul_right_cancel (congrArg Subtype.val hab))
  have _ : Finite (ℕ → ℤˣ) :=
    Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := H.toSubgroup)).symm
  exact not_finite (ℕ → ℤˣ)

/-- The corestriction `Rep.toDiscreteRep` sends the regular module `ℤ[G]`, `G = ∏_ℕ {±1}`, to the
zero discrete module.
Catalogue: nt-con-the-discrete-module-functor-m-m-on-g-modules. -/
theorem subsingleton_toDiscreteRep_leftRegular :
    Subsingleton (Rep.toDiscreteRep.obj (Rep.leftRegular ℤ (ℕ → ℤˣ))).obj := by
  have h : ∀ x : (Rep.toDiscreteRep.obj (Rep.leftRegular ℤ (ℕ → ℤˣ))).obj, x.1 = 0 := fun x => by
    have hx : x.1 ∈ (Rep.leftRegular ℤ (ℕ → ℤˣ)).discretePart := x.2
    exact eq_bot_iff.1 discretePart_leftRegular_eq_bot hx
  exact ⟨fun x y => Subtype.ext ((h x).trans (h y).symm)⟩

/-- Continuous cohomology of a trivial group vanishes in degree `2`.
(Helper for `galoisH2_self_subsingleton`.) -/
theorem subsingleton_inhomogeneousCohomology_two {k G : Type} [CommRing k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Subsingleton G] (A : Rep.{0} k G)
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul k A]
    (hA : Continuous fun p : G × A => A.ρ p.1 p.2) :
    Subsingleton (ContinuousCohomology.inhomogeneousCohomology A hA 2) := by
  have hρ : ∀ (g : G) (x : A), A.ρ g x = x := fun g x => by
    rw [Subsingleton.elim g 1, map_one, Module.End.one_apply]
  let K := ContinuousCohomology.inhomogeneousCochains A hA
  have hex : K.ExactAt 2 := by
    rw [HomologicalComplex.exactAt_iff' K 1 2 3 (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro (x₂ : C(Fin 2 → G, A)) _
    refine ⟨(ContinuousMap.const _ (x₂ fun _ => 1) : C(Fin 1 → G, A)), ?_⟩
    refine ContinuousMap.ext fun g => ?_
    change (_root_.inhomogeneousCochains.d A 1).hom (fun _ => x₂ fun _ => 1) g = x₂ g
    rw [_root_.inhomogeneousCochains.d_hom_apply]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hρ]
    rw [Subsingleton.elim g (fun _ => 1)]
    simp
  exact ModuleCat.isZero_iff_subsingleton.1 ((K.exactAt_iff_isZero_homology 2).1 hex)

/-- `H²(K/K) = 0`: the trivial extension has trivial Brauer group.
Catalogue: nt-not-notation-h-2-l-k-for-galois-cohomology-of-the-multiplicative. -/
theorem galoisH2_self_subsingleton (K : Type) [Field K] : Subsingleton (galoisH2 K K) := by
  have _ : Subsingleton (K ≃ₐ[K] K) :=
    ⟨fun σ τ => AlgEquiv.ext fun x => (σ.commutes x).trans (τ.commutes x).symm⟩
  let _ : TopologicalSpace (Rep.ofAlgebraAutOnUnits K K) := ⊥
  have _ : DiscreteTopology (Rep.ofAlgebraAutOnUnits K K) := ⟨rfl⟩
  have _ : ∀ [SMul ℤ (Rep.ofAlgebraAutOnUnits K K)],
      ContinuousConstSMul ℤ (Rep.ofAlgebraAutOnUnits K K) :=
    ⟨fun _ => continuous_of_discreteTopology⟩
  exact subsingleton_inhomogeneousCohomology_two _ _

open scoped GaloisCohomology in
/-- For a finite Galois extension `L/K` (Krull topology discrete), `H²(L/K)`, written with the
scoped notation, is the abstract group cohomology `H²(Gal(L/K), L^×)` of Mathlib's
`groupCohomology`, the group the sources use for finite `L/K`.
Catalogue: nt-not-notation-h-2-l-k-for-galois-cohomology-of-the-multiplicative. -/
theorem galoisH2_iso_groupCohomology (K L : Type) [Field K] [Field L] [Algebra K L]
    [IsGalois K L] [FiniteDimensional K L] :
    Nonempty (H²(L/K) ≅ groupCohomology (Rep.ofAlgebraAutOnUnits K L) 2) := by
  let _ : TopologicalSpace (Rep.ofAlgebraAutOnUnits K L) := ⊥
  have _ : DiscreteTopology (Rep.ofAlgebraAutOnUnits K L) := ⟨rfl⟩
  have _ : ∀ [SMul ℤ (Rep.ofAlgebraAutOnUnits K L)],
      ContinuousConstSMul ℤ (Rep.ofAlgebraAutOnUnits K L) :=
    ⟨fun _ => continuous_of_discreteTopology⟩
  exact nonempty_inhomogeneousCohomology_iso_of_discreteTopology _ _ 2

/-- `L^×` is a discrete `Gal(L/K)`-module: `u` is fixed by the open subgroup `Gal(L/K(u))`.
(Helper for `galoisH2_eq_cohomology`.) -/
theorem isDiscrete_ofAlgebraAutOnUnits (K L : Type) [Field K] [Field L] [Algebra K L]
    [IsGalois K L] : (Rep.ofAlgebraAutOnUnits K L).IsDiscrete := by
  refine isDiscrete_of_openSubgroup _ fun a => ?_
  obtain ⟨u, rfl⟩ : ∃ u : Lˣ, (Additive.ofMul u : Rep.ofAlgebraAutOnUnits K L) = a :=
    ⟨Additive.toMul a, rfl⟩
  have : FiniteDimensional K (IntermediateField.adjoin K {(u : L)}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (u : L))
  refine ⟨⟨(IntermediateField.adjoin K {(u : L)}).fixingSubgroup,
    IntermediateField.fixingSubgroup_isOpen _⟩, fun τ hτ => ?_⟩
  have hx : τ • (u : L) = u :=
    (mem_fixingSubgroup_iff _).1 hτ _ (IntermediateField.mem_adjoin_simple_self K _)
  have hu : τ • u = u := Units.ext (by
    simp only [AlgEquiv.smul_units_def, AlgEquiv.smul_def, Units.coe_map,
      MonoidHom.coe_coe] at hx ⊢
    exact hx)
  change Additive.ofMul (τ • u) = Additive.ofMul u
  rw [hu]

/-- `H²(L/K)` is the continuous cohomology `DiscreteRep.cohomology` in degree `2` of `Gal(L/K)`
(Krull topology) with coefficients in the discrete module `L^×`: continuous cochains, not all
cochains, for infinite `L/K`.
Catalogue: nt-not-notation-h-2-l-k-for-galois-cohomology-of-the-multiplicative. -/
theorem galoisH2_eq_cohomology (K L : Type) [Field K] [Field L] [Algebra K L] [IsGalois K L] :
    galoisH2 K L = DiscreteRep.cohomology
      (⟨Rep.ofAlgebraAutOnUnits K L, isDiscrete_ofAlgebraAutOnUnits K L⟩ :
        DiscreteRep ℤ (L ≃ₐ[K] L)) 2 :=
  rfl

end GaloisCohomologySanity

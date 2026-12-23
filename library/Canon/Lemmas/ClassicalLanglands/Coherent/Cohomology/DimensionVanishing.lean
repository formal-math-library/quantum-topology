import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Pushforward
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Support
import Mathlib.Topology.KrullDimension

/-!
# Vanishing of cohomology above the dimension

On a separated Noetherian scheme a quasi-coherent module supported in a closed set all whose
irreducible closed subsets have height less than `q` has no cohomology in degree `q`. The proof
is by Noetherian induction on the closed set: a module is compared with the direct image of its
restriction to an affine open meeting the set.

## Main results

* `AlgebraicGeometry.Scheme.Modules.openCohomology_top_eq_zero_of_height_lt`
* `AlgebraicGeometry.Scheme.Modules.openCohomology_top_eq_zero_of_topologicalKrullDim_le`
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

/-- In a Noetherian space, an irreducible closed subset of the closure of a set that misses the
set is strictly smaller than one contained in the closure. -/
theorem TopologicalSpace.IrreducibleCloseds.exists_lt_of_subset_closure {α : Type*}
    [TopologicalSpace α] [NoetherianSpace α] {s : Set α} {Z : IrreducibleCloseds α}
    (hZ : (Z : Set α) ⊆ closure s) (hd : Disjoint (Z : Set α) s) :
    ∃ Z' : IrreducibleCloseds α, Z < Z' ∧ (Z' : Set α) ⊆ closure s := by
  obtain ⟨S, hSf, hSc, hSi, hS⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (isClosed_closure (s := s))
  let S' := {t ∈ S | (t ∩ s).Nonempty}
  have hS'f : S'.Finite := hSf.subset fun _ ht => ht.1
  have hsub : s ⊆ ⋃₀ S' := fun x hx => by
    obtain ⟨t, ht, hxt⟩ := hS.subset (subset_closure hx)
    exact ⟨t, ⟨ht, x, hxt, hx⟩, hxt⟩
  have hcl : closure s ⊆ ⋃₀ S' := by
    refine closure_minimal hsub ?_
    rw [Set.sUnion_eq_biUnion]
    exact hS'f.isClosed_biUnion fun t ht => hSc t ht.1
  obtain ⟨t, ht, hZt⟩ := isIrreducible_iff_sUnion_isClosed.1 Z.isIrreducible hS'f.toFinset
    (fun t ht => hSc t (hS'f.mem_toFinset.1 ht).1)
    (by rw [hS'f.coe_toFinset]; exact hZ.trans hcl)
  have ht' : t ∈ S' := hS'f.mem_toFinset.1 ht
  obtain ⟨x, hxt, hxs⟩ := ht'.2
  refine ⟨⟨t, hSi t ht'.1, hSc t ht'.1⟩, lt_of_le_of_ne hZt ?_,
    hS ▸ Set.subset_sUnion_of_mem ht'.1⟩
  rintro rfl
  exact hd.notMem_of_mem_left hxt hxs

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The stalk vanishes at a point of an open all whose smaller affine opens have no sections. -/
theorem isZeroAt_of_forall_app_eq_zero {M : X.Modules} {x : X} (O : X.Opens) (hx : x ∈ O)
    (h : ∀ V : X.Opens, IsAffineOpen V → V ≤ O → ∀ s : Γ(M, V), s = 0) : IsZeroAt M x := by
  intro a
  obtain ⟨W, hxW, s, rfl⟩ := M.presheaf.exists_germ_eq a
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ W ⊓ O from ⟨hxW, hx⟩)
      (W ⊓ O).isOpen
  have hVW' : V ≤ W ⊓ O := hVW
  have e : M.presheaf.germ V x hxV (M.res (hVW'.trans inf_le_left) s) =
      M.presheaf.germ W x hxW s := TopCat.Presheaf.germ_res_apply ..
  rw [← e, h V hV (hVW'.trans inf_le_right) (M.res (hVW'.trans inf_le_left) s)]
  exact map_zero _

/-- A module that vanishes at every point of an open has no sections over it. -/
theorem eq_zero_of_forall_isZeroAt {M : X.Modules} {V : X.Opens} (h : ∀ x ∈ V, IsZeroAt M x)
    (s : Γ(M, V)) : s = 0 :=
  TopCat.Presheaf.section_ext ⟨M.presheaf, M.isSheaf⟩ V s 0
    fun x hx => (h x hx _).trans (map_zero _).symm

/-- The direct image of the restriction to an open vanishes outside the closure of the part of
the support in the open. -/
theorem isZeroAt_pushforward_restrict {M : X.Modules} {W : Set X} (hM : SupportedIn M W)
    (U : X.Opens) {x : X} (hx : x ∉ closure (W ∩ U)) :
    IsZeroAt ((pushforward U.ι).obj (M.restrict U.ι)) x := by
  refine isZeroAt_of_forall_app_eq_zero
    ⟨(closure (W ∩ U))ᶜ, isClosed_closure.isOpen_compl⟩ hx fun V _ hV s => ?_
  refine (ConcreteCategory.bijective_of_isIso (M.restrictAppIso U.ι (U.ι ⁻¹ᵁ V)).hom).1
    ((eq_zero_of_forall_isZeroAt (fun y hy => hM y fun hyW => ?_) _).trans (map_zero _).symm)
  obtain ⟨z, hz, rfl⟩ := hy
  exact hV hz (subset_closure ⟨hyW, z.2⟩)

/-- The unit of restriction to an open is bijective on sections over smaller opens. -/
theorem bijective_restrict_unit_app (M : X.Modules) {U V : X.Opens} (hV : V ≤ U) :
    Function.Bijective (((restrictAdjunction U.ι).unit.app M).app V) := by
  have h : V ≤ U.ι ''ᵁ (U.ι ⁻¹ᵁ V) := fun y hy => ⟨⟨y, hV hy⟩, hy, rfl⟩
  rw [restrictAdjunction_unit_app_app]
  refine ⟨res_injective_of_le (U.ι.image_preimage_le V) h, fun s => ⟨M.res h s, ?_⟩⟩
  exact (res_res h (U.ι.image_preimage_le V) s).trans (res_self s)

/-- The kernel of the unit of restriction vanishes on the open. -/
theorem isZeroAt_kernel_restrict_unit (M : X.Modules) {U : X.Opens} {x : X} (hx : x ∈ U) :
    IsZeroAt (kernel ((restrictAdjunction U.ι).unit.app M)) x := by
  refine isZeroAt_of_forall_app_eq_zero U hx fun V _ hV s => ?_
  refine app_injective_of_mono (kernel.ι ((restrictAdjunction U.ι).unit.app M)) V
    (((bijective_restrict_unit_app M hV).1 ?_).trans (map_zero _).symm)
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, kernel.condition, map_zero]
  rfl

/-- A quasi-coherent quotient of the direct image of the restriction by the image of the module
vanishes on the open. -/
theorem isZeroAt_of_unit_comp_eq_zero (M : X.Modules) {U : X.Opens} {Q : X.Modules}
    (p : (pushforward U.ι).obj (M.restrict U.ι) ⟶ Q) [Epi p]
    [((pushforward U.ι).obj (M.restrict U.ι)).IsQuasicoherent] [Q.IsQuasicoherent]
    (hp : (restrictAdjunction U.ι).unit.app M ≫ p = 0) {x : X} (hx : x ∈ U) : IsZeroAt Q x := by
  refine isZeroAt_of_forall_app_eq_zero U hx fun V hVaff hV s => ?_
  obtain ⟨t, rfl⟩ := app_surjective_of_epi hVaff p s
  obtain ⟨y, rfl⟩ := (bijective_restrict_unit_app M hV).2 t
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, hp]
  rfl

/-- A module supported in an empty set has no cohomology. -/
theorem openCohomology_eq_zero_of_supportedIn {M : X.Modules} {W : Set X} (h : SupportedIn M W)
    (hW : W = ∅) {U : X.Opens} {n : ℕ} (α : openCohomology U M n) : α = 0 := by
  subst hW
  rw [← Abelian.Ext.comp_mk₀_id α, (isZero_of_supportedIn_empty h).eq_of_src (𝟙 M) 0,
    Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]

/-- **Vanishing above the dimension of the support.** -/
theorem openCohomology_top_eq_zero_of_height_lt [IsNoetherian X] [X.IsSeparated] (q : ℕ)
    {M : X.Modules} [M.IsQuasicoherent] {W : Closeds X} (hM : SupportedIn M (W : Set X))
    (hW : ∀ Z : IrreducibleCloseds X, (Z : Set X) ⊆ W → Order.height Z < q)
    (α : openCohomology (⊤ : X.Opens) M q) : α = 0 := by
  induction q generalizing M W with
  | zero =>
    refine openCohomology_eq_zero_of_supportedIn hM
      (Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_) α
    exact absurd (hW ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
      (W.isClosed.closure_subset_iff.2 (Set.singleton_subset_iff.2 hx))) (by simp)
  | succ q ih =>
    induction W using WellFoundedLT.induction generalizing M with
    | ind W ihW =>
    rcases (W : Set X).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact openCohomology_eq_zero_of_supportedIn hM h α
    obtain ⟨U, hU, hxU⟩ := exists_isAffineOpen_mem x
    have : IsAffine U := hU
    have : IsAffineHom U.ι := by
      have : IsAffineHom (U.ι ≫ terminal.from X) := by
        rw [terminal.comp_from]; infer_instance
      exact IsAffineHom.of_comp U.ι (terminal.from X)
    let η : M ⟶ (pushforward U.ι).obj (M.restrict U.ι) := (restrictAdjunction U.ι).unit.app M
    let N := (pushforward U.ι).obj (M.restrict U.ι)
    have : N.IsQuasicoherent := isQuasicoherent_pushforward_obj U.ι
    let K := kernel η
    have : K.IsQuasicoherent := isQuasicoherent_kernel η
    let J := Abelian.coimage η
    have : J.IsQuasicoherent := isQuasicoherent_cokernel (kernel.ι η)
    let f : J ⟶ N := Abelian.factorThruCoimage η
    have : Mono f := inferInstanceAs (Mono (Abelian.factorThruCoimage η))
    let Q := cokernel f
    have : Q.IsQuasicoherent := isQuasicoherent_cokernel f
    have hS₁ : (ShortComplex.mk _ _ (cokernel.condition (kernel.ι η))).ShortExact :=
      ⟨ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)⟩
    have hS₂ : (ShortComplex.mk _ _ (cokernel.condition f)).ShortExact :=
      ⟨ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)⟩
    have hU' : IsClosed ((W : Set X) \ U) := W.isClosed.inter U.isOpen.isClosed_compl
    -- the quotient is supported in a set of smaller height
    have hQ : SupportedIn Q (closure ((W : Set X) ∩ U) \ U) := fun y hy => by
      by_cases hyU : y ∈ U
      · refine isZeroAt_of_unit_comp_eq_zero M (cokernel.π f) ?_ hyU
        change η ≫ cokernel.π f = 0
        rw [← Abelian.coimage.fac η, Category.assoc, cokernel.condition, comp_zero]
      · exact (isZeroAt_pushforward_restrict hM U fun h => hy ⟨h, hyU⟩).of_epi (cokernel.π f)
    have hQ₀ : ∀ γ : openCohomology (⊤ : X.Opens) Q q, γ = 0 := by
      refine ih (W := ⟨_, isClosed_closure.inter U.isOpen.isClosed_compl⟩) hQ fun Z hZ => ?_
      obtain ⟨Z', hlt, hZ'⟩ := IrreducibleCloseds.exists_lt_of_subset_closure
        (fun y hy => (hZ hy).1) (Set.disjoint_left.2 fun y hy hy' => (hZ hy).2 hy'.2)
      have h' := (Order.height_add_one_le hlt).trans_lt
        (hW Z' (hZ'.trans (W.isClosed.closure_subset_iff.2 Set.inter_subset_left)))
      rwa [Nat.cast_succ, ENat.add_lt_add_iff_right ENat.one_ne_top] at h'
    -- the image of the class in the coimage vanishes
    have hJ : α.comp (Abelian.Ext.mk₀ (cokernel.π (kernel.ι η))) (add_zero (q + 1)) = 0 := by
      obtain ⟨γ, hγ⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS₂
        (α.comp (Abelian.Ext.mk₀ (cokernel.π (kernel.ι η))) (add_zero (q + 1)))
        (isAcyclicOn_pushforward_of_isAffineOpen U.ι (M.restrict U.ι) (W := ⊤)
          (isAffineOpen_top (U : Scheme.{u})) q _) rfl
      rw [← hγ, hQ₀ γ, Abelian.Ext.zero_comp]
    obtain ⟨β, rfl⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS₁ α hJ
    have hlt : (⟨_, hU'⟩ : Closeds X) < W :=
      lt_of_le_of_ne (fun y hy => hy.1) fun h => (h.symm ▸ hx : x ∈ (⟨_, hU'⟩ : Closeds X)).2 hxU
    have hK : SupportedIn K ((W : Set X) \ U) := fun y hy => by
      by_cases hyU : y ∈ U
      · exact isZeroAt_kernel_restrict_unit M hyU
      · exact (hM y fun h => hy ⟨h, hyU⟩).of_mono (kernel.ι η)
    rw [ihW _ hlt hK (fun Z hZ => hW Z (hZ.trans fun y hy => hy.1)) β, Abelian.Ext.zero_comp]

/-- **On a separated Noetherian scheme of dimension at most `d` quasi-coherent modules have no
cohomology above degree `d`.** -/
theorem openCohomology_top_eq_zero_of_topologicalKrullDim_le [IsNoetherian X] [X.IsSeparated]
    (M : X.Modules) [M.IsQuasicoherent] {d : ℕ} (hd : topologicalKrullDim X ≤ d) {n : ℕ}
    (hn : d ≤ n) (α : openCohomology (⊤ : X.Opens) M (n + 1)) : α = 0 := by
  refine openCohomology_top_eq_zero_of_height_lt (n + 1) (W := ⊤)
    (fun x hx => (hx trivial).elim) (fun Z _ => ?_) α
  have h : (Order.height Z : WithBot ℕ∞) ≤ ((d : ℕ∞) : WithBot ℕ∞) :=
    (Order.height_le_krullDim Z).trans hd
  exact (WithBot.coe_le_coe.1 h).trans_lt (Nat.cast_lt.2 (Nat.lt_succ_of_le hn))

end AlgebraicGeometry.Scheme.Modules

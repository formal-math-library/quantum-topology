import Canon.AlgebraicGeometry.PoissonScheme
import Canon.Lemmas.AlgebraicGeometry.DegenerateSpace
import Canon.Lemmas.AlgebraicGeometry.DoubledPlane
import Canon.Lemmas.Poisson.PlaneBracket

/-!
# Tests for Poisson schemes and Lagrangian subschemes

Affine four-space with the standard bracket is one open symplectic leaf.  Its plane `y₁ = y₂ = 0`
is Lagrangian; the plane `x₂ = y₂ = 0` has the right dimension and is not coisotropic, the whole
space is coisotropic and has the wrong dimension, and the plane `y₁ = y₂ = 0` counted twice is
coisotropic and has the right dimension and is not reduced.  With the zero bracket there is no leaf.
When the bracket is scaled by `x₁` in the first pair of coordinates the leaf is the complement of
the hyperplane `x₁ = 0`, and a coisotropic plane of half dimension inside that hyperplane is not
Lagrangian.
-/

namespace PoissonSchemeTest

open AlgebraicGeometry AlgebraicGeometry.SymplecticSpace CategoryTheory TopologicalSpace

universe u

variable (K : Type u) [Field K]

/-- Affine four-space with the standard bracket. -/
noncomputable abbrev standard : PoissonScheme K where
  toScheme := space K
  structureMap := proj K
  bracket U := @poisson K _ U ((proj K).sectionsAlgebra U) (proj_algebraMap U)
  map_bracket h f g := map_brack h f g

/-- Affine four-space with the zero bracket. -/
noncomputable abbrev abelian : PoissonScheme K where
  toScheme := space K
  structureMap := proj K
  bracket U := @PoissonPlane.zeroBracket K Γ(space K, U) _ _ ((proj K).sectionsAlgebra U)
  map_bracket _ _ _ := map_zero _

/-- Affine four-space with the bracket in which `{x₁, y₁} = x₁` and `{x₂, y₂} = 1`. -/
noncomputable abbrev degenerate : PoissonScheme K where
  toScheme := space K
  structureMap := proj K
  bracket U := @degPoisson K _ U ((proj K).sectionsAlgebra U) (proj_algebraMap U)
  map_bracket h f g := map_degBrack h f g

variable {K}

/-- Two sections that commute still commute after restriction to a smaller open set. -/
theorem sectionBracket_restrict_eq_zero {k : Type u} [Field k] (X : PoissonScheme k)
    {U V : X.toScheme.Opens} (h : V ≤ U) (f g : Γ(X.toScheme, U))
    (hfg : X.sectionBracket U f g = 0) :
    X.sectionBracket V ((X.toScheme.presheaf.map (homOfLE h).op).hom f)
      ((X.toScheme.presheaf.map (homOfLE h).op).hom g) = 0 :=
  (X.map_bracket h f g).symm.trans ((congrArg _ hfg).trans (map_zero _))

/-- The bracket is local: two functions on an open set that commute on each of two open sets
covering it commute on it, as the structure sheaf is a sheaf. -/
theorem sectionBracket_eq_zero_of_cover {k : Type u} [Field k] (X : PoissonScheme k)
    {U V W : X.toScheme.Opens} (hV : V ≤ U) (hW : W ≤ U) (hU : U ≤ V ⊔ W)
    (f g : Γ(X.toScheme, U))
    (h₁ : X.sectionBracket V ((X.toScheme.presheaf.map (homOfLE hV).op).hom f)
      ((X.toScheme.presheaf.map (homOfLE hV).op).hom g) = 0)
    (h₂ : X.sectionBracket W ((X.toScheme.presheaf.map (homOfLE hW).op).hom f)
      ((X.toScheme.presheaf.map (homOfLE hW).op).hom g) = 0) :
    X.sectionBracket U f g = 0 :=
  X.toScheme.sheaf.eq_of_locally_eq₂ (homOfLE hV) (homOfLE hW) hU _ _
    (((X.map_bracket hV f g).trans h₁).trans (map_zero _).symm)
    (((X.map_bracket hW f g).trans h₂).trans (map_zero _).symm)

/-- The bracket of the standard space pairs `x₁` with `y₁` and `x₂` with `y₂`, in this order. -/
theorem standard_bracket (U : (space K).Opens) :
    (standard K).sectionBracket U (coord U 0) (coord U 1) = 1 ∧
      (standard K).sectionBracket U (coord U 2) (coord U 3) = 1 ∧
        (standard K).sectionBracket U (coord U 0) (coord U 3) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> show brack U _ _ = _ <;> simp [brack, d_coord]

/-- The Hamiltonian derivation of `f` applied to `g` is the bracket, so it is skew. -/
theorem hamiltonian_apply {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (P : PoissonAlgebra R A) (f g : A) :
    P.hamiltonianMap f g = P.bracket f g ∧ P.hamiltonianMap f f = 0 :=
  ⟨rfl, P.bracket_self f⟩

/-- The symplectic condition passes to smaller open sets. -/
theorem isSymplectic_mono {k : Type u} [Field k] (X : PoissonScheme k) {U W : X.toScheme.Opens}
    (h : U ≤ W) (hW : X.IsSymplectic W) : X.IsSymplectic U := by
  refine ⟨?_, fun V hV hVU => hW.2 V hV (hVU.trans h)⟩
  have := hW.1
  rw [← X.toScheme.homOfLE_ι h, Category.assoc]
  infer_instance

/-- Any bracket is symplectic on the empty open set. -/
theorem isSymplectic_bot {k : Type u} [Field k] (X : PoissonScheme k) :
    X.IsSymplectic (⊥ : X.toScheme.Opens) := by
  have : IsEmpty (⊥ : X.toScheme.Opens).toScheme :=
    ⟨fun x => x.2⟩
  refine ⟨inferInstance, fun V _ hV => ?_⟩
  obtain rfl : V = ⊥ := le_bot_iff.1 hV
  let := X.structureMap.sectionsAlgebra (⊥ : X.toScheme.Opens)
  have : Subsingleton Γ(X.toScheme, ⊥) := inferInstance
  have : Subsingleton (Derivation k Γ(X.toScheme, ⊥) Γ(X.toScheme, ⊥)) :=
    ⟨fun _ _ => Derivation.ext fun _ => Subsingleton.elim _ _⟩
  have := Module.subsingleton Γ(X.toScheme, ⊥) (KaehlerDifferential k Γ(X.toScheme, ⊥))
  exact ⟨Function.injective_of_subsingleton _, fun b => ⟨0, Subsingleton.elim _ _⟩⟩

/-- The standard bracket is symplectic on the whole space. -/
theorem isSymplectic_top : (standard K).IsSymplectic (⊤ : (space K).Opens) := by
  constructor
  · have := smooth_proj (k := K)
    show Smooth ((⊤ : (space K).Opens).ι ≫ proj K)
    infer_instance
  · intro V hV _
    let := (proj K).sectionsAlgebra V
    exact bijective_lift hV (proj_algebraMap V) _ fun f g => rfl

/-- The whole standard space is an open symplectic leaf. -/
theorem isOpenSymplecticLeaf_top :
    (standard K).IsOpenSymplecticLeaf (⊤ : (space K).Opens) :=
  ⟨by simpa using! isConnected_univ_space (K := K), isSymplectic_top, fun _ h _ _ => top_le_iff.1 h⟩

/-- A connected open set strictly inside the standard space is not a leaf: a leaf is maximal. -/
theorem not_isOpenSymplecticLeaf_of_lt (U : (space K).Opens) (hU : U ≠ ⊤) :
    ¬ (standard K).IsOpenSymplecticLeaf U := fun h =>
  hU (h.2.2 ⊤ le_top (by simpa using! isConnected_univ_space (K := K)) isSymplectic_top).symm

/-- The plane `y₁ = y₂ = 0` is a Lagrangian subscheme of the standard space. -/
theorem isLagrangian_plane :
    haveI := isClosedImmersion_planeIn (surjective_lagrangianMap (k := K))
    (standard K).IsLagrangian (planeIn (lagrangianMap (k := K))) :=
  haveI := isClosedImmersion_planeIn (surjective_lagrangianMap (k := K))
  ⟨⊤, isOpenSymplecticLeaf_top, Set.subset_univ _,
    fun _ f g hf hg => app_brack_eq_zero f g hf hg,
    fun x hx => dimension_plane surjective_lagrangianMap x hx, geometricallyReduced_plane _⟩

/-- A Lagrangian subscheme is reduced. -/
theorem isReduced_of_isLagrangian {k : Type u} [Field k] {X : PoissonScheme k} {L : Scheme.{u}}
    {i : L ⟶ X.toScheme} [IsImmersion i] (h : X.IsLagrangian i) : IsReduced L := by
  obtain ⟨-, -, -, -, -, h⟩ := h
  exact self_of_isIntegral_of_geometrically h.geometrically_isReduced

/-- The plane `y₁ = y₂ = 0` counted twice, `y₁² = y₂ = 0`, is coisotropic of half the dimension and
is not Lagrangian: the form pairs its tangent vectors `∂/∂x₁` and `∂/∂y₁` to `1`. -/
theorem not_isLagrangian_doubledPlane : ¬ (standard K).IsLagrangian (doubleIn (k := K)) :=
  fun h => not_isReduced_double (isReduced_of_isLagrangian h)

/-- The plane `x₂ = y₂ = 0` has half the dimension and is not Lagrangian. -/
theorem not_isLagrangian_symplecticPlane :
    haveI := isClosedImmersion_planeIn (surjective_symplecticMap (k := K))
    ¬ (standard K).IsLagrangian (planeIn (symplecticMap (k := K))) := by
  have := isClosedImmersion_planeIn (surjective_symplecticMap (k := K))
  rintro ⟨U, hU, -, hc, -⟩
  obtain rfl : U = (⊤ : (space K).Opens) :=
    (hU.2.2 ⊤ le_top (by simpa using! isConnected_univ_space (K := K)) isSymplectic_top).symm
  have h := hc ⊤ _ _ app_symplecticMap_coord.1 app_symplecticMap_coord.2
  rw [show (standard K).sectionBracket ⊤ (coord ⊤ 2) (coord ⊤ 3) = 1 from
    brack_coord_two_three ⊤, map_one] at h
  have : Nonempty ↥((planeIn (symplecticMap (k := K))) ⁻¹ᵁ (⊤ : (space K).Opens)) :=
    ⟨⟨Classical.arbitrary _, trivial⟩⟩
  exact one_ne_zero h

/-- The whole standard space is not a Lagrangian subscheme of itself: its dimension is too
large. -/
theorem not_isLagrangian_id : ¬ (standard K).IsLagrangian (𝟙 (space K)) := by
  rintro ⟨U, -, -, -, hd, -⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Coord K)
  have hx : IsClosed ({(⟨m, hm.isPrime⟩ : PrimeSpectrum (Coord K))} : Set (space K)) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 hm
  have h := hd _ hx
  have h4 := ringKrullDim_stalk hx
  change ringKrullDim ((space K).presheaf.stalk _) + ringKrullDim ((space K).presheaf.stalk _) =
    ringKrullDim ((space K).presheaf.stalk _) at h
  rw [h4] at h
  erw [h4] at h
  norm_cast at h

/-- With the zero bracket there is no open symplectic leaf. -/
theorem not_isOpenSymplecticLeaf_abelian (U : (space K).Opens) :
    ¬ (abelian K).IsOpenSymplecticLeaf U := by
  rintro ⟨⟨⟨x, hx⟩, -⟩, ⟨-, hnd⟩, -⟩
  obtain ⟨V, hV, hxV, hVU⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ U from hx)
  let := (proj K).sectionsAlgebra V
  obtain ⟨ω, hω⟩ := (hnd V hV hVU).2 (((standard K).bracket V).hamiltonianMap (coord V 0))
  have h0 : ((abelian K).bracket V).hamiltonianMap.liftKaehlerDifferential = 0 := by
    refine LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation K Γ(space K, V))
      fun f => ?_
    rw [Derivation.liftKaehlerDifferential_comp_D]
    rfl
  rw [h0, LinearMap.zero_apply] at hω
  have h := congrArg (fun D : Derivation K Γ(space K, V) Γ(space K, V) => D (coord V 1)) hω
  have h1 : brack V (coord V 0) (coord V 1) = 1 := by simp [brack, d_coord]
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  exact zero_ne_one (h.trans h1)

/-- With the zero bracket nothing is Lagrangian. -/
theorem not_isLagrangian_abelian {L : Scheme.{u}} (i : L ⟶ space K) [IsImmersion i] :
    ¬ (abelian K).IsLagrangian i := fun ⟨U, hU, _⟩ => not_isOpenSymplecticLeaf_abelian U hU

/-- An open set on which the degenerate bracket is symplectic avoids the hyperplane `x₁ = 0`. -/
theorem le_hyperplaneCompl_of_isSymplectic {W : (space K).Opens}
    (hW : (degenerate K).IsSymplectic W) : W ≤ hyperplaneCompl := by
  intro x hx
  by_contra hxU
  obtain ⟨V, hV, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset hx
  let := (proj K).sectionsAlgebra V
  exact not_surjective_lift_degBrack hxV hxU (proj_algebraMap V) _ (fun f g => rfl)
    (hW.2 V hV hVW).2

/-- The leaf of the degenerate bracket is the complement of the hyperplane, a proper open set. -/
theorem isOpenSymplecticLeaf_degenerate :
    (degenerate K).IsOpenSymplecticLeaf (hyperplaneCompl : (space K).Opens) := by
  let U : (space K).Opens := hyperplaneCompl
  refine ⟨⟨⟨⟨⊥, Ideal.isPrime_bot⟩, MvPolynomial.X_ne_zero 0⟩,
    (PreirreducibleSpace.isPreirreducible_univ.open_subset U.isOpen
      (Set.subset_univ _)).isPreconnected⟩, ⟨?_, fun V hV hVU => ?_⟩,
    fun W hUW _ hW => le_antisymm (le_hyperplaneCompl_of_isSymplectic hW) hUW⟩
  · have := smooth_proj (k := K)
    show Smooth (U.ι ≫ proj K)
    infer_instance
  · let := (proj K).sectionsAlgebra V
    exact bijective_lift_degBrack hV hVU (proj_algebraMap V) _ fun f g => rfl

/-- The plane `x₁ = x₂ = 0` is coisotropic of half dimension for the degenerate bracket, lies
outside its leaf, and is not Lagrangian. -/
theorem not_isLagrangian_boundaryPlane :
    haveI := isClosedImmersion_planeIn (surjective_boundaryMap (k := K))
    ¬ (degenerate K).IsLagrangian (planeIn (boundaryMap (k := K))) := by
  have := isClosedImmersion_planeIn (surjective_boundaryMap (k := K))
  rintro ⟨U, hU, hr, -⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty (Spec (.of (MvPolynomial (Fin 2) K))))
  exact boundary_notMem x (le_hyperplaneCompl_of_isSymplectic hU.2.1 (hr ⟨x, rfl⟩))

end PoissonSchemeTest

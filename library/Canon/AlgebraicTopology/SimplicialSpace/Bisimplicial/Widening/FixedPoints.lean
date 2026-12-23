import Canon.AlgebraicTopology.SimplicialSpace.Bisimplicial
import Mathlib.Analysis.Real.Cardinality

universe v

open CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory.SimplicialObject.Widening.FixedPoints

/-- Auxiliary: the cocountable topology on `ℝ`, in which a set is open if it is empty or has
countable complement.
Catalogue: ht-not-fixed-points-of-a-simplicial-g-space. -/
@[instance_reducible]
def cocountableTopology : TopologicalSpace ℝ where
  IsOpen s := s.Nonempty → sᶜ.Countable
  isOpen_univ _ := by
    rw [Set.compl_univ]
    exact Set.countable_empty
  isOpen_inter s t := by
    rintro hs ht ⟨x, hxs, hxt⟩
    rw [Set.compl_inter]
    exact (hs ⟨x, hxs⟩).union (ht ⟨x, hxt⟩)
  isOpen_sUnion := by
    rintro s h ⟨x, t, hts, hzt⟩
    rw [Set.compl_sUnion]
    exact Set.Countable.mono (Set.sInter_subset_of_mem (Set.mem_image_of_mem _ hts))
      (h t hts ⟨x, hzt⟩)

/-- Auxiliary: the definition of the open sets of the cocountable topology, unfolded.
Catalogue: ht-not-fixed-points-of-a-simplicial-g-space. -/
theorem isOpen_iff {s : Set ℝ} :
    @IsOpen ℝ cocountableTopology s ↔ (s.Nonempty → sᶜ.Countable) :=
  Iff.rfl

/-- Compact subsets of the cocountable line are finite.
Catalogue: ht-not-fixed-points-of-a-simplicial-g-space. -/
theorem finite_of_isCompact {K : Set ℝ} (hK : @IsCompact ℝ cocountableTopology K) :
    K.Finite := by
  let _ := cocountableTopology
  classical
  have key : ∀ C : Set ℝ, C.Countable → C ⊆ K → C.Finite := by
    intro C hC hCK
    obtain ⟨F, hF⟩ := hK.elim_directed_cover (fun F : Finset ℝ => Cᶜ ∪ ↑F)
      (fun F => isOpen_iff.2 fun _ => hC.mono (by
        intro x
        simp only [Set.compl_union, compl_compl, Set.mem_inter_iff, Set.mem_compl_iff,
          Finset.mem_coe]
        tauto))
      (fun x _ => Set.mem_iUnion.2 ⟨{x}, Or.inr (Finset.mem_singleton_self x)⟩)
      (fun F G => ⟨F ∪ G, by
        intro x
        simp only [Set.mem_union, Set.mem_compl_iff, Finset.mem_coe, Finset.coe_union]
        tauto, by
        intro x
        simp only [Set.mem_union, Set.mem_compl_iff, Finset.mem_coe, Finset.coe_union]
        tauto⟩)
    refine F.finite_toSet.subset fun x hx => ?_
    rcases hF (hCK hx) with h | h
    · exact absurd hx h
    · exact h
  by_contra h
  let f : ℕ → ℝ := fun n => (Set.Infinite.natEmbedding K h n : ℝ)
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (Set.Infinite.natEmbedding K h).injective
  exact Set.infinite_range_of_injective hf <| key _ (Set.countable_range f)
    (by rintro _ ⟨n, rfl⟩; exact Subtype.prop _)

/-- The cocountable line is not a k-space, in any universe of test spaces: `ℝ ∖ {0}` meets the
image of every compact Hausdorff space in a finite, hence closed, set, and is not closed.
Catalogue: ht-not-fixed-points-of-a-simplicial-g-space. -/
theorem not_uCompactlyGeneratedSpace_cocountable :
    ¬ @UCompactlyGeneratedSpace.{v} ℝ cocountableTopology := by
  let _ := cocountableTopology
  intro h
  have hc : IsClosed ({0}ᶜ : Set ℝ) := by
    refine UCompactlyGeneratedSpace.isClosed fun S f ↦ ?_
    have hfin : (({0}ᶜ : Set ℝ) ∩ Set.range f).Finite :=
      (finite_of_isCompact (isCompact_range f.continuous)).subset Set.inter_subset_right
    have hcl : IsClosed (({0}ᶜ : Set ℝ) ∩ Set.range f) :=
      isOpen_compl_iff.1 (isOpen_iff.2 fun _ ↦ by
        rw [compl_compl]
        exact hfin.countable)
    have heq : f ⁻¹' ({0}ᶜ : Set ℝ) = f ⁻¹' (({0}ᶜ : Set ℝ) ∩ Set.range f) := by
      ext x
      simp
    rw [heq]
    exact hcl.preimage f.continuous
  have hcount : ({0}ᶜ : Set ℝ).Countable := by
    have h0 := isOpen_iff.1 hc.isOpen_compl ⟨0, by simp⟩
    simpa using h0
  apply Cardinal.not_countable_real
  rw [← Set.union_compl_self ({0} : Set ℝ)]
  exact (Set.countable_singleton 0).union hcount

/-- Multiplication by a non-zero real is continuous for the cocountable topology (the preimage
of a countable set under an injective map is countable).
Catalogue: ht-not-fixed-points-of-a-simplicial-g-space. -/
theorem continuous_mul_cocountable {c : ℝ} (hc : c ≠ 0) :
    @Continuous ℝ ℝ cocountableTopology cocountableTopology (fun x ↦ c * x) := by
  let _ := cocountableTopology
  refine continuous_def.2 fun s hs ↦ isOpen_iff.2 fun ⟨x, hx⟩ ↦ ?_
  have hsc : sᶜ.Countable := isOpen_iff.1 hs ⟨_, hx⟩
  exact hsc.preimage (mul_right_injective₀ hc)

/-- The cocountable line as an object of `TopCat`.
Catalogue: ht-not-fixed-points-of-a-simplicial-g-space. -/
def cocountableLine : TopCat.{0} :=
  @TopCat.of ℝ cocountableTopology

/-- The points of the cocountable line are the reals.
Catalogue: ht-not-fixed-points-of-a-simplicial-g-space. -/
def real : cocountableLine ≃ ℝ := Equiv.refl ℝ

/-- Multiplication by a non-zero real, as a continuous self-map of the cocountable line.
Catalogue: ht-not-fixed-points-of-a-simplicial-g-space. -/
def mulMap {c : ℝ} (hc : c ≠ 0) : C(cocountableLine, cocountableLine) where
  toFun x := real.symm (c * real x)
  continuous_toFun := continuous_mul_cocountable hc

/-- The group `ℤˣ = {±1}` acting on the cocountable line by `x ↦ ±x`.
Catalogue: ht-not-fixed-points-of-a-simplicial-g-space. -/
def signAction : Action TopCat.{0} ℤˣ where
  V := cocountableLine
  ρ :=
    { toFun := fun g ↦ (ConcreteCategory.ofHom (mulMap (Int.cast_ne_zero.2 (Units.ne_zero g))) :
        cocountableLine ⟶ cocountableLine)
      map_one' := by
        refine TopCat.hom_ext (ContinuousMap.ext fun x ↦ ?_)
        change real.symm ((((1 : ℤˣ) : ℤ) : ℝ) * real x) = x
        rw [Units.val_one, Int.cast_one, one_mul, Equiv.symm_apply_apply]
      map_mul' := fun g h ↦ by
        refine TopCat.hom_ext (ContinuousMap.ext fun x ↦ ?_)
        change real.symm ((((g * h : ℤˣ) : ℤ) : ℝ) * real x) =
          real.symm (((g : ℤ) : ℝ) * real (real.symm (((h : ℤ) : ℝ) * real x)))
        rw [Equiv.apply_symm_apply, Units.val_mul, Int.cast_mul, mul_assoc] }

/-- The instance: the simplicial `ℤˣ`-space constant at `signAction`, in `Action TopCat ℤˣ`
(arbitrary spaces) and not in `GT`.
See more: Schwede, Global homotopy theory, p. 739, prose, pdf p. 756.
Catalogue: ht-not-fixed-points-of-a-simplicial-g-space. -/
def constSign : SimplicialObject (Action TopCat.{0} ℤˣ) :=
  (SimplicialObject.const _).obj signAction

/-- The cone on the fixed-point diagram of a `G`-space `Y` whose point is the subspace
`{y | ∀ g, g y = y}`, with the inclusion as projection.
Catalogue: ht-not-fixed-points-of-a-simplicial-g-space. -/
def fixedPointsCone {G : Type} [Group G] (Y : Action TopCat.{0} G) :
    Cone ((Action.fixedPointDiagram TopCat ⊤).obj Y) where
  pt := TopCat.of {x : Y.V // ∀ g : G, TopCat.Hom.hom (Y.ρ g) x = x}
  π :=
    { app _ := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      naturality _ _ g := by ext x; exact (x.2 g.1).symm }

/-- Auxiliary: the subspace of fixed points is a limit of the fixed-point diagram.
Catalogue: ht-not-fixed-points-of-a-simplicial-g-space. -/
def fixedPointsConeIsLimit {G : Type} [Group G] (Y : Action TopCat.{0} G) :
    IsLimit (fixedPointsCone Y) where
  lift s := TopCat.ofHom ⟨fun x ↦ ⟨s.π.app (SingleObj.star _) x, fun g ↦
      ConcreteCategory.congr_hom
        (s.w (show SingleObj.star (⊤ : Subgroup G) ⟶ SingleObj.star _ from ⟨g, trivial⟩)) x⟩,
    (s.π.app _).hom.continuous.subtype_mk _⟩
  fac _ _ := rfl
  uniq _ m hm := by
    ext x; exact Subtype.ext (ConcreteCategory.congr_hom (hm (SingleObj.star _)) x)

/-- Auxiliary: `Y^G` is homeomorphic to the subspace `{y | ∀ g, g y = y}`.
Catalogue: ht-not-fixed-points-of-a-simplicial-g-space. -/
noncomputable def fixedPointsIso {G : Type} [Group G] (Y : Action TopCat.{0} G) :
    (Action.fixedPointsFunctor TopCat.{0} ⊤).obj Y ≅ (fixedPointsCone Y).pt :=
  limit.isoLimitCone ⟨_, fixedPointsConeIsLimit Y⟩

/-- Auxiliary: under `fixedPointsIso` the inclusion `X^G ⟶ X` is the subspace inclusion.
Catalogue: ht-not-fixed-points-of-a-simplicial-g-space. -/
theorem fixedPointsι_app_fixedPointsIso_inv {G : Type} [Group G]
    (X : SimplicialObject (Action TopCat.{0} G)) (n : SimplexCategoryᵒᵖ)
    (x : (fixedPointsCone (X.obj n)).pt) :
    (fixedPointsι X).app n ((fixedPointsIso (X.obj n)).inv x) = x.1 :=
  ConcreteCategory.congr_hom
    (limit.isoLimitCone_inv_π ⟨_, fixedPointsConeIsLimit (X.obj n)⟩ (SingleObj.star _)) x

/-- The fixed points evaluated at the instance: in every degree the inclusion `X^G ⟶ X` has
image exactly `{0}` (`-1` fixes `0` alone), so `(X^G)_n` lies over the single point `0` of the
uncountable `X_n`.
See more: Schwede, Global homotopy theory, p. 739, prose, pdf p. 756.
Catalogue: ht-not-fixed-points-of-a-simplicial-g-space. -/
theorem range_fixedPointsι_app (n : SimplexCategoryᵒᵖ) :
    Set.range (fun x ↦ real ((fixedPointsι constSign).app n x)) = {0} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    let z := (fixedPointsIso (constSign.obj n)).hom x
    have hz : (fixedPointsι constSign).app n x = z.1 := by
      rw [← fixedPointsι_app_fixedPointsIso_inv constSign n z]
      exact congrArg ((fixedPointsι constSign).app n)
        (ConcreteCategory.congr_hom (fixedPointsIso (constSign.obj n)).hom_inv_id x).symm
    have h := z.2 (-1)
    change real.symm ((((-1 : ℤˣ) : ℤ) : ℝ) * real z.1) = z.1 at h
    have h' := congrArg real h
    rw [Equiv.apply_symm_apply, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h'
    change real ((fixedPointsι constSign).app n x) = 0
    rw [hz]
    linarith
  · intro hy
    change y = 0 at hy
    refine ⟨(fixedPointsIso (constSign.obj n)).inv ⟨real.symm 0, fun g ↦ ?_⟩, ?_⟩
    · change real.symm (((g : ℤ) : ℝ) * real (real.symm 0)) = real.symm 0
      rw [Equiv.apply_symm_apply, mul_zero]
    · change real ((fixedPointsι constSign).app n _) = y
      rw [hy]
      exact (congrArg real (fixedPointsι_app_fixedPointsIso_inv constSign n _)).trans
        (real.apply_symm_apply 0)

/-- The dropped assumption fails of the instance: no level `X_n` is a k-space, so `X` is not a
simplicial object of `GT`.
See more: Schwede, Global homotopy theory, p. 739, prose, pdf p. 756.
Catalogue: ht-not-fixed-points-of-a-simplicial-g-space. -/
theorem not_uCompactlyGeneratedSpace_obj_V (n : SimplexCategoryᵒᵖ) :
    ¬ UCompactlyGeneratedSpace.{v} (constSign.obj n).V :=
  not_uCompactlyGeneratedSpace_cocountable

end CategoryTheory.SimplicialObject.Widening.FixedPoints

/-
The maps of decorated cobordisms on state spaces, as functions of the cobordism.
-/
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.ActsAs
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Maps
import Canon.Bridge.Proofs.CGP.State.Functor.Empty

/-!
# Maps of decorated cobordisms on state spaces

For a pairing by the values at a level not divisible by `4` every decorated cobordism has exactly
one map of state spaces. It takes composites to composites, relabellings to relabellings of
states, unions to the products of states, and proportional cobordisms to proportional maps.

## Main definitions

* `Canon.IsStatePairing.inducedMap`: the map of a decorated cobordism.
* `Canon.IsStatePairing.relabelSpace`: the map of a relabelling.

## Main results

* `Canon.IsStatePairing.inducedMap_comp`, `inducedMap_relabel`, `inducedMap_relabelIn`,
  `inducedMap_disjointSum_comp`, `unionProduct_natural`, `ActsAs.inducedMap_eq`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.IsStatePairing

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r} (hr : ¬ 4 ∣ r) (hP : IsStatePairing P)
  {A A' A'' B B' B'' R R' S S' T T' U : DecoratedSurface r}

/-- The map of state spaces of a decorated cobordism. -/
def inducedMap (K : DecoratedCobordism S T) :
    decoratedStateSpace P S →ₗ[ℂ] decoratedStateSpace P T :=
  (exists_isStateSpaceMap hP (existsUnique_isZValue_of_not_dvd hr)
    (fun _ _ _ _ h h' ↦ h.isDiffeomorphic h')
    (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ ↦
      IsComposite.isDiffeomorphic_assoc (fun h h' ↦ h.isDiffeomorphic h') h₁ h₂ h₃ h₄) K).choose

/-- The map of a cobordism is a map of it. -/
theorem isStateSpaceMap_inducedMap (K : DecoratedCobordism S T) :
    IsStateSpaceMap P K (hP.inducedMap hr K) :=
  (exists_isStateSpaceMap hP (existsUnique_isZValue_of_not_dvd hr)
    (fun _ _ _ _ h h' ↦ h.isDiffeomorphic h')
    (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ ↦
      IsComposite.isDiffeomorphic_assoc (fun h h' ↦ h.isDiffeomorphic h') h₁ h₂ h₃ h₄) K).choose_spec

/-- The map of a cobordism takes a state to the composite. -/
theorem inducedMap_vector {W : DecoratedCobordism (empty r) S} {K : DecoratedCobordism S T}
    {X : DecoratedCobordism (empty r) T} (h : IsComposite W K X) :
    hP.inducedMap hr K (universalSpace.vector (P S) W) = universalSpace.vector (P T) X :=
  ((hP.isStateSpaceMap_inducedMap hr K) W).2 X h

/-- Diffeomorphic cobordisms have one map. -/
theorem inducedMap_congr {K K' : DecoratedCobordism S T} (h : K.IsDiffeomorphic K') :
    hP.inducedMap hr K = hP.inducedMap hr K' :=
  isStateSpaceMap_unique h (hP.isStateSpaceMap_inducedMap hr K)
    (hP.isStateSpaceMap_inducedMap hr K')

/-- The map of a composite is the composite of the maps. -/
theorem inducedMap_comp {K : DecoratedCobordism R S} {K' : DecoratedCobordism S T} {K''}
    (h : IsComposite K K' K'') :
    hP.inducedMap hr K'' = hP.inducedMap hr K' ∘ₗ hP.inducedMap hr K :=
  isStateSpaceMap_comp hP (existsUnique_isZValue_of_not_dvd hr)
    (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ ↦
      IsComposite.isDiffeomorphic_assoc (fun h h' ↦ h.isDiffeomorphic h') h₁ h₂ h₃ h₄) h
    (hP.isStateSpaceMap_inducedMap hr K) (hP.isStateSpaceMap_inducedMap hr K')
    (hP.isStateSpaceMap_inducedMap hr K'')

/-- The map of an identity cylinder is the identity. -/
theorem inducedMap_identityCylinder (S : DecoratedSurface r) :
    hP.inducedMap hr S.identityCylinder = LinearMap.id :=
  isStateSpaceMap_unique (isDiffeomorphic_refl _) (hP.isStateSpaceMap_inducedMap hr _)
    (isStateSpaceMap_identityCylinder hP (existsUnique_isZValue_of_not_dvd hr)
      (fun _ _ _ _ h h' ↦ h.isDiffeomorphic h') S)

/-- The map of a relabelling of surfaces. -/
def relabelSpace (L : Relabelling S T) :
    decoratedStateSpace P S →ₗ[ℂ] decoratedStateSpace P T :=
  hP.inducedMap hr (S.identityCylinder.relabel L)

/-- The map of a relabelling relabels states. -/
theorem relabelSpace_vector (L : Relabelling S T) (W : DecoratedCobordism (empty r) S) :
    hP.relabelSpace hr L (universalSpace.vector (P S) W) =
      universalSpace.vector (P T) (W.relabel L) :=
  hP.inducedMap_vector hr (isComposite_relabel_identityCylinder W L)

/-- The map of two relabellings in turn. -/
theorem relabelSpace_relabelSpace (L : Relabelling S T) (L' : Relabelling T U)
    (x : decoratedStateSpace P S) :
    hP.relabelSpace hr L' (hP.relabelSpace hr L x) = hP.relabelSpace hr (L.trans L') x :=
  LinearMap.congr_fun (hP.inducedMap_comp hr
    ((isComposite_relabel_identityCylinder _ L').of_isDiffeomorphic (isDiffeomorphic_refl _)
      (isDiffeomorphic_refl _) (isDiffeomorphic_relabel_relabel _ L L'))).symm x

/-- A relabelling along the identity does nothing. -/
theorem relabelSpace_of_eq (L : Relabelling S S) (h : ∀ x, L.toDiffeomorph x = x) :
    hP.relabelSpace hr L = LinearMap.id :=
  LinearMap.ext_on_range universalSpace.span_vector fun W ↦ by
    rw [relabelSpace_vector, LinearMap.id_apply]
    exact hP.vector_eq_of_isDiffeomorphic (existsUnique_isZValue_of_not_dvd hr)
      (isDiffeomorphic_relabel_of_eq W L h)

/-- A relabelling followed by its inverse does nothing. -/
theorem relabelSpace_symm_apply (L : Relabelling S T) (x : decoratedStateSpace P T) :
    hP.relabelSpace hr L (hP.relabelSpace hr L.symm x) = x := by
  rw [relabelSpace_relabelSpace,
    hP.relabelSpace_of_eq hr _ fun y ↦ L.toDiffeomorph.apply_symm_apply y, LinearMap.id_apply]

/-- A relabelling after its inverse does nothing. -/
theorem relabelSpace_apply_symm (L : Relabelling S T) (x : decoratedStateSpace P S) :
    hP.relabelSpace hr L.symm (hP.relabelSpace hr L x) = x := by
  rw [relabelSpace_relabelSpace,
    hP.relabelSpace_of_eq hr _ fun y ↦ L.toDiffeomorph.symm_apply_apply y, LinearMap.id_apply]

/-- The map of a relabelled cobordism. -/
theorem inducedMap_relabel (K : DecoratedCobordism S T) (L : Relabelling T U) :
    hP.inducedMap hr (K.relabel L) = hP.relabelSpace hr L ∘ₗ hP.inducedMap hr K :=
  hP.inducedMap_comp hr (isComposite_relabel_identityCylinder K L)

/-- The map of a cobordism entered through a relabelling. -/
theorem inducedMap_relabelIn (K : DecoratedCobordism S T) (L : Relabelling R S) :
    hP.inducedMap hr (K.relabelIn L) = hP.inducedMap hr K ∘ₗ hP.relabelSpace hr L :=
  hP.inducedMap_comp hr
    (IsComposite.relabel_left L (isComposite_identityCylinder_left (K.relabelIn L)))

/-- The maps of two disjoint sums in turn are the map of the sum of the composites. -/
theorem inducedMap_disjointSum_comp {M₁ : DecoratedCobordism R S} {M₂ : DecoratedCobordism S T}
    {M : DecoratedCobordism R T} {N₁ : DecoratedCobordism R' S'} {N₂ : DecoratedCobordism S' T'}
    {N : DecoratedCobordism R' T'} (hM : IsComposite M₁ M₂ M) (hN : IsComposite N₁ N₂ N)
    (x : decoratedStateSpace P (R.disjointUnion R')) :
    hP.inducedMap hr (M₂.disjointSum N₂) (hP.inducedMap hr (M₁.disjointSum N₁) x) =
      hP.inducedMap hr (M.disjointSum N) x :=
  LinearMap.congr_fun (hP.inducedMap_comp hr (hM.disjointUnion hN
    (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
    (isDisjointUnion_disjointSum _ _))).symm x

/-- The map of a disjoint sum with both ends relabelled part by part, at the incoming end. -/
theorem inducedMap_disjointSum_relabelIn (M : DecoratedCobordism S T) (L : Relabelling R S)
    (N : DecoratedCobordism S' T') (L' : Relabelling R' S')
    (x : decoratedStateSpace P (R.disjointUnion R')) :
    hP.inducedMap hr ((M.relabelIn L).disjointSum (N.relabelIn L')) x =
      hP.inducedMap hr (M.disjointSum N) (hP.relabelSpace hr (L.sum L') x) := by
  rw [hP.inducedMap_congr hr (isDiffeomorphic_disjointSum_relabelIn M L N L'),
    inducedMap_relabelIn, LinearMap.comp_apply]

/-- The map of a disjoint sum relabelled part by part at the outgoing end. -/
theorem inducedMap_disjointSum_relabel (M : DecoratedCobordism R S) (L : Relabelling S T)
    (N : DecoratedCobordism R' S') (L' : Relabelling S' T')
    (x : decoratedStateSpace P (R.disjointUnion R')) :
    hP.inducedMap hr ((M.relabel L).disjointSum (N.relabel L')) x =
      hP.relabelSpace hr (L.sum L') (hP.inducedMap hr (M.disjointSum N) x) := by
  rw [hP.inducedMap_congr hr (isDiffeomorphic_disjointSum_relabel M L N L'), inducedMap_relabel,
    LinearMap.comp_apply]

/-- Cobordisms acting alike up to a factor have proportional maps beside an identity. -/
theorem _root_.Canon.DecoratedCobordism.ActsAs.inducedMap_eq {K K' : DecoratedCobordism S T}
    {c : ℂ} (h : ActsAs P c K K') (B : DecoratedSurface r) :
    hP.inducedMap hr (B.identityCylinder.disjointSum K) =
      c • hP.inducedMap hr (B.identityCylinder.disjointSum K') :=
  LinearMap.ext_on_range universalSpace.span_vector fun W ↦ by
    obtain ⟨X, hX⟩ := exists_isComposite W (B.identityCylinder.disjointSum K)
    obtain ⟨X', hX'⟩ := exists_isComposite W (B.identityCylinder.disjointSum K')
    rw [LinearMap.smul_apply, inducedMap_vector hr hP hX, inducedMap_vector hr hP hX', h hX hX']

/-- The product of the classes of states is natural in both factors. -/
theorem unionProduct_natural
    {β : decoratedStateSpace P A →ₗ[ℂ] decoratedStateSpace P B →ₗ[ℂ]
      decoratedStateSpace P (A.disjointUnion B)}
    (hβ : ∀ W W' U, DecoratedCobordism.IsDisjointUnion W W' U →
      β (universalSpace.vector (P A) W) (universalSpace.vector (P B) W') =
        universalSpace.vector (P _) (U.changeEmptyIn (B := empty r)))
    {β' : decoratedStateSpace P A' →ₗ[ℂ] decoratedStateSpace P B' →ₗ[ℂ]
      decoratedStateSpace P (A'.disjointUnion B')}
    (hβ' : ∀ W W' U, DecoratedCobordism.IsDisjointUnion W W' U →
      β' (universalSpace.vector (P A') W) (universalSpace.vector (P B') W') =
        universalSpace.vector (P _) (U.changeEmptyIn (B := empty r)))
    (M : DecoratedCobordism A A') (N : DecoratedCobordism B B') (a : decoratedStateSpace P A)
    (b : decoratedStateSpace P B) :
    hP.inducedMap hr (M.disjointSum N) (β a b) =
      β' (hP.inducedMap hr M a) (hP.inducedMap hr N b) := by
  suffices h : β.compr₂ (hP.inducedMap hr (M.disjointSum N)) =
      β'.compl₁₂ (hP.inducedMap hr M) (hP.inducedMap hr N) from
    LinearMap.congr_fun (LinearMap.congr_fun h a) b
  refine LinearMap.ext_on_range universalSpace.span_vector fun W ↦
    LinearMap.ext_on_range universalSpace.span_vector fun W' ↦ ?_
  obtain ⟨X, hX⟩ := exists_isComposite W M
  obtain ⟨Y, hY⟩ := exists_isComposite W' N
  rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    hβ W W' _ (isDisjointUnion_disjointSum W W'), inducedMap_vector hr hP hX,
    inducedMap_vector hr hP hY, hβ' X Y _ (isDisjointUnion_disjointSum X Y)]
  exact hP.inducedMap_vector hr (hX.disjointUnion hY (isDisjointUnion_disjointSum _ _)
    (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)).changeEmptyIn

end Canon.IsStatePairing

end

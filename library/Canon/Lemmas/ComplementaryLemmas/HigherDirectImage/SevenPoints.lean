import Canon.Lemmas.ComplementaryLemmas.HigherDirectImage.ConnectedSections
import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# Two strata that only the first higher direct image tells apart

A space of seven points is the union of an open cone over a circle and of two further points, one
near the whole circle and one near an arc. On the cone every locally constant sheaf is constant, and
its direct image is constant. But the first higher direct image of a constant sheaf has the first
cohomology of the circle as its stalk at one of the two further points, and is zero at the other.

## Main results

* `ComplementaryLemmas.SevenPoints.isLocallyConstant_rightDerived_zero`: in degree zero the direct images
  from the strata are locally constant on the strata.
* `ComplementaryLemmas.SevenPoints.exists_not_isLocallyConstant`: in degree one they are not.
-/

open CategoryTheory Limits MicrolocalSheaf Opposite TopologicalSpace Topology TopCat.Sheaf
  TopCat.Sheaf.Microlocal

noncomputable section

namespace ComplementaryLemmas

/-- Seven points: a circle, made of two points and the two arcs between them, the apex of a cone
over it, and two further points. -/
inductive SevenPoints
  /-- The apex of the cone. -/
  | apex
  /-- The first point of the circle. -/
  | west
  /-- The second point of the circle. -/
  | east
  /-- The first arc of the circle. -/
  | north
  /-- The second arc of the circle. -/
  | south
  /-- A point whose neighbourhoods contain the circle. -/
  | bottom
  /-- A point whose neighbourhoods contain the first arc. -/
  | side
  deriving DecidableEq

namespace SevenPoints

instance : Fintype SevenPoints :=
  ⟨{apex, west, east, north, south, bottom, side}, fun x ↦ by cases x <;> decide⟩

/-- The points different from a given one in its least neighbourhood. -/
def above : SevenPoints → Finset SevenPoints
  | apex => {west, east, north, south}
  | west => {north, south}
  | east => {north, south}
  | north => ∅
  | south => ∅
  | bottom => {side, west, east, north, south}
  | side => {north}

instance : PartialOrder SevenPoints where
  le x y := x = y ∨ y ∈ above x
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableLE SevenPoints := fun x y ↦ inferInstanceAs (Decidable (x = y ∨ y ∈ above x))

instance : TopologicalSpace SevenPoints := Topology.upperSet _

/-- The cone over the circle. -/
def cone : Set SevenPoints := Set.Ici apex

/-- The two points outside the cone. -/
def base : Set SevenPoints := {bottom, side}

instance : DecidablePred (· ∈ cone) := fun x ↦ inferInstanceAs (Decidable (apex ≤ x))

instance : DecidablePred (· ∈ base) := fun x ↦ inferInstanceAs (Decidable (x = bottom ∨ x = side))

/-- The least neighbourhood of a point. -/
def least (x : SevenPoints) : Opens SevenPoints :=
  ⟨Set.Ici x, IsUpperSet.isOpen_iff_isUpperSet.2 (isUpperSet_Ici x)⟩

/-- The base is the complement of the cone. -/
theorem base_eq : base = coneᶜ := Set.ext (by decide)

/-- The cone is open. -/
theorem isOpen_cone : IsOpen cone := (least apex).isOpen

/-- The base is closed. -/
theorem isClosed_base : IsClosed base := base_eq ▸ isOpen_cone.isClosed_compl

/-- The base lies in the closure of the cone. -/
theorem base_subset_closure_cone : base ⊆ closure cone := by
  rw [IsUpperSet.closure_eq_lowerClosure]
  exact fun x hx ↦ ⟨north, by decide, by revert x; decide⟩

/-- The inclusion of a subspace. -/
abbrev incl (S : Set SevenPoints) : TopCat.of S ⟶ TopCat.of SevenPoints :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Open subsets of a subspace contain the least neighbourhoods of their points. -/
theorem map_least_le {S : Set SevenPoints} {x : TopCat.of S} {V : Opens (TopCat.of S)}
    (hx : x ∈ V) : (Opens.map (incl S)).obj (least x.1) ≤ V := by
  obtain ⟨W, hW, h⟩ := isOpen_induced_iff.1 V.isOpen
  exact fun y hy ↦ h.le (IsUpperSet.isOpen_iff_isUpperSet.1 hW hy (h.ge hx))

/-- The part of the least neighbourhood of a point in a subspace. -/
abbrev leastIn (S : Set SevenPoints) (x : SevenPoints) : Opens (TopCat.of S) :=
  (Opens.map (incl S)).obj (least x)

/-- Least neighbourhoods are connected. -/
theorem isPreconnected_leastIn {S : Set SevenPoints} {x : SevenPoints} (hx : x ∈ S) :
    _root_.IsPreconnected (leastIn S x : Set (TopCat.of S)) := by
  rintro u v hu hv huv ⟨y, hy, hyu⟩ ⟨z, hz, hzv⟩
  have hxx : (⟨x, hx⟩ : TopCat.of S) ∈ leastIn S x := le_refl x
  rcases huv hxx with h | h
  · exact ⟨z, hz, map_least_le (V := ⟨u, hu⟩) h hz, hzv⟩
  · exact ⟨y, hy, hyu, map_least_le (V := ⟨v, hv⟩) h hy⟩

/-- In the cone the least neighbourhood of `bottom` is the circle. -/
theorem leastIn_bottom : leastIn cone bottom = leastIn cone west ⊔ leastIn cone east := by
  ext ⟨x, hx⟩
  change bottom ≤ x ↔ west ≤ x ∨ east ≤ x
  revert x
  decide

/-- In the cone the least neighbourhood of `side` is the first arc. -/
theorem leastIn_side : leastIn cone side = leastIn cone north := by
  ext ⟨x, hx⟩
  change side ≤ x ↔ north ≤ x
  revert x
  decide

/-- The traces on the cone of all least neighbourhoods are connected. -/
theorem isConnected_leastIn (x : SevenPoints) :
    _root_.IsConnected (leastIn cone x : Set (TopCat.of cone)) := by
  have h {y : SevenPoints} (hy : y ∈ cone) :
      _root_.IsConnected (leastIn cone y : Set (TopCat.of cone)) :=
    ⟨⟨⟨y, hy⟩, le_refl y⟩, isPreconnected_leastIn hy⟩
  by_cases hx : x ∈ cone
  · exact h hx
  · obtain rfl | rfl : x = bottom ∨ x = side := by revert x; decide
    · rw [leastIn_bottom]
      exact IsConnected.union ⟨⟨north, by decide⟩, (by decide : west ≤ north),
        (by decide : east ≤ north)⟩ (h (by decide)) (h (by decide))
    · rw [leastIn_side]
      exact h (by decide)

variable {k : Type} [Field k]

/-- A locally constant sheaf on the cone is constant. -/
theorem nonempty_frame {F : (TopCat.of cone).Sheaf (ModuleCat.{0} k)} (hF : F.IsLocallyConstant) :
    Nonempty (Frame F ⊤) := by
  obtain ⟨U, hx, hU⟩ := hF ⟨apex, by decide⟩
  obtain ⟨φ⟩ := nonempty_frame_of_isConstant F U hU
  exact ⟨φ.restrict fun y _ ↦ map_least_le hx y.2⟩

/-- The direct image of a locally constant sheaf on the cone is constant, so it is locally constant
on the base. -/
theorem isLocallyConstant_pushforward {F : (TopCat.of cone).Sheaf (ModuleCat.{0} k)}
    (hF : F.IsLocallyConstant) : ((pullback (ModuleCat.{0} k) (incl base)).obj
      ((pushforward (ModuleCat.{0} k) (incl cone)).obj F)).IsLocallyConstant := by
  obtain ⟨φ⟩ := nonempty_frame hF
  exact isLocallyConstant_of_isConstant (isConstant_pullback (incl base)
    (isConstant_pushforward (incl cone) φ fun y ↦ ⟨least y, le_refl y, fun W hy x hx ↦
      IsUpperSet.isOpen_iff_isUpperSet.1 W.isOpen hx hy, isConnected_leastIn y⟩))

/-- The base is connected. -/
theorem preconnectedSpace_base : PreconnectedSpace (TopCat.of base) := by
  have h : (leastIn base bottom : Set (TopCat.of base)) = Set.univ :=
    Set.eq_univ_of_forall fun ⟨x, hx⟩ ↦ by
      change bottom ≤ x
      revert x
      decide
  exact ⟨h ▸ isPreconnected_leastIn (by decide)⟩

/-- The first higher direct image of a constant sheaf on the cone is not locally constant on the
base. -/
theorem not_isLocallyConstant_rightDerived {F : (TopCat.of cone).Sheaf (ModuleCat.{0} k)}
    (φ : Frame F ⊤) [Nontrivial φ.fiber] : ¬ ((pullback (ModuleCat.{0} k) (incl base)).obj
      (((pushforward (ModuleCat.{0} k) (incl cone)).rightDerived 1).obj F)).IsLocallyConstant := by
  intro h
  have := preconnectedSpace_base
  obtain ⟨e⟩ := h.nonempty_stalk_equiv ⟨bottom, by decide⟩ ⟨side, by decide⟩
  have hleast (x : SevenPoints) (W : Opens (TopCat.of SevenPoints)) (hx : x ∈ W) : least x ≤ W :=
    fun y hy ↦ IsUpperSet.isOpen_iff_isUpperSet.1 W.isOpen hy hx
  -- the stalk at `side` vanishes
  let eside : pushforward (ModuleCat.{0} k) (incl cone) ⋙ moduleStalk k side ≅
      moduleStalk k (⟨north, by decide⟩ : TopCat.of cone) :=
    pushforwardIsoSections (incl cone) (le_refl side) (hleast side) ≪≫
      sectionsIsoStalk (by decide : side ≤ north) fun W hW ↦ leastIn_side.le.trans (map_least_le hW)
  have := preservesFiniteLimits_of_natIso eside.symm
  have := preservesFiniteColimits_of_natIso eside.symm
  have hside := isZero_obj_rightDerived (pushforward (ModuleCat.{0} k) (incl cone))
    (moduleStalk k side) 0 F
  -- so does the stalk at `bottom`
  let G := ((pushforward (ModuleCat.{0} k) (incl cone)).rightDerived 1).obj F
  have hbottom : IsZero ((moduleStalk k bottom).obj G) :=
    hside.of_iso (((pullbackStalkIso (incl base) ⟨bottom, by decide⟩).app G).symm ≪≫
      e.toModuleIso ≪≫ (pullbackStalkIso (incl base) ⟨side, by decide⟩).app G)
  let I := injectiveResolution F
  have hex : ((I.cocomplex.sc' 0 1 2).map (sectionsOver k (leastIn cone bottom))).Exact :=
    ShortComplex.exact_of_iso (ShortComplex.mapNatIso _ (pushforwardIsoSections (incl cone)
      (le_refl bottom) (hleast bottom)) ≪≫
        (sectionsOver k (leastIn cone bottom)).mapShortComplex.mapIso
          (I.cocomplex.isoSc' 0 1 2 (by simp) (by simp)))
      ((isZero_obj_rightDerived_iff _ _ 1 I).1 hbottom)
  rw [leastIn_bottom] at hex
  refine not_exact_of_disjoint φ I (isPreconnected_leastIn (by decide))
    (isPreconnected_leastIn (by decide)) (A := leastIn cone north) (B := leastIn cone south)
    (p := ⟨north, by decide⟩) (q := ⟨south, by decide⟩) ?_ ?_ (le_refl north) (le_refl south) hex
  · ext ⟨x, hx⟩
    change west ≤ x ∧ east ≤ x ↔ north ≤ x ∨ south ≤ x
    revert x
    decide
  · ext ⟨x, hx⟩
    change north ≤ x ∧ south ≤ x ↔ False
    revert x
    decide

/-- In degree zero the direct images from each of the two strata are locally constant on the strata
in its closure. -/
theorem isLocallyConstant_rightDerived_zero {S T : Set SevenPoints} (hS : S = cone ∨ S = base)
    (hT : T = cone ∨ T = base) (h : T ⊆ closure S) {F : (TopCat.of S).Sheaf (ModuleCat.{0} k)}
    (hF : F.IsLocallyConstant) : ((pullback (ModuleCat.{0} k) (incl T)).obj
      (((pushforward (ModuleCat.{0} k) (incl S)).rightDerived 0).obj F)).IsLocallyConstant := by
  have hlim : PreservesFiniteLimits (pushforward (ModuleCat.{0} k) (incl S)) := inferInstance
  refine (locallyConstant (TopCat.of T) k).prop_of_iso ((pullback (ModuleCat.{0} k) (incl T)).mapIso
    ((pushforward (ModuleCat.{0} k) (incl S)).rightDerivedZeroIsoSelf.app F)).symm ?_
  have hself (S : Set SevenPoints) {F : (TopCat.of S).Sheaf (ModuleCat.{0} k)}
      (hF : F.IsLocallyConstant) : ((pullback (ModuleCat.{0} k) (incl S)).obj
        ((pushforward (ModuleCat.{0} k) (incl S)).obj F)).IsLocallyConstant := by
    have := isIso_inducingCounit (R := k) (i := incl S) IsInducing.subtypeVal
    exact (locallyConstant (TopCat.of S) k).prop_of_iso
      ((asIso (pullbackPushforwardAdjunction (ModuleCat.{0} k) (incl S)).counit).app F).symm hF
  obtain rfl | rfl := hS <;> obtain rfl | rfl := hT
  · exact hself _ hF
  · exact isLocallyConstant_pushforward hF
  · exact absurd (isClosed_base.closure_eq ▸ h (show apex ∈ cone by decide)) (by decide)
  · exact hself _ hF

variable (k) in
/-- In degree one the direct image of some locally constant sheaf on the cone is not locally
constant on the base. -/
theorem exists_not_isLocallyConstant : ∃ F : (TopCat.of cone).Sheaf (ModuleCat.{0} k),
    F.IsLocallyConstant ∧ ¬ ((pullback (ModuleCat.{0} k) (incl base)).obj
      (((pushforward (ModuleCat.{0} k) (incl cone)).rightDerived 1).obj F)).IsLocallyConstant := by
  let F : (TopCat.of cone).Sheaf (ModuleCat.{0} k) :=
    (constantSheaf (Opens.grothendieckTopology (TopCat.of cone)) (ModuleCat.{0} k)).obj (.of k k)
  obtain ⟨φ⟩ := nonempty_frame_constantSheaf (TopCat.of cone) (ModuleCat.of k k)
  obtain ⟨z, hz⟩ := TopCat.exists_ne_zero_constantSheaf_stalk (TopCat.of cone) (ModuleCat.of k k)
    ⟨apex, by decide⟩
  have : Nontrivial φ.fiber :=
    ⟨(φ.equiv ⟨apex, by decide⟩ trivial).symm z, 0, fun h ↦ hz (by simpa using h)⟩
  exact ⟨F, isLocallyConstant_of_isConstant (isConstant_of_frame_top φ),
    not_isLocallyConstant_rightDerived φ⟩

end SevenPoints

end ComplementaryLemmas

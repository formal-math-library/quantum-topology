/-
Functors on surfaces with values in pointed sets, from properties of surfaces.
-/
import Canon.Lemmas.FactorizationHomology.SurfaceInvariant
import Canon.Lemmas.InfinityCat.NerveWeakCocone
import Canon.Lemmas.InfinityCat.Thickening
import Canon.Lemmas.InfinityCat.TruthValuesPointed

/-!
# Functors on surfaces with values in pointed sets

A property `P` of surfaces inherited along morphisms gives a map from the ∞-category of
surfaces to the product of the nerve of pointed finite sets with the nerve of the category of
pointed sets, over the first factor; the underlying ∞-category of this target is the nerve of
the category of pointed sets, which is not a poset.  The map sends a surface `M` to the
one-point set when `M` does not have the property and to a pointed set with two points when
it has.

Suppose that no disjoint union of model disks has the property.  Then the map is constant on
the disks over every surface `m`, at the one-point set, which has exactly one morphism to
every pointed set.  So the cocone that the map makes on the disks over `m` has a morphism of
cocones to every cocone: it is a weak colimit cocone.  It is not a colimit cocone when `m` has
the property: the value at `m` then has two different morphisms to itself, which agree on the
disks over `m`.

## Main definitions and results

* `FactorizationHomology.Mfld2Op.pointedOfInvariant P hP`: the map.
* `FactorizationHomology.pointedUnderlyingIso`: the underlying ∞-category of the target is the
  nerve of the category of pointed sets.
* `FactorizationHomology.exists_weak_cocone_pointedOfInvariant`: the weak colimit cocone.
* `FactorizationHomology.exists_hom_ne_pointedOfInvariant`: the two morphisms.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

namespace FactorizationHomology

variable {s : Bool}

/-- The underlying ∞-category of the product of the nerve of pointed finite sets with the
nerve of the category of pointed sets, over the first factor, is the nerve of the category of
pointed sets. -/
noncomputable def pointedUnderlyingIso :
    nerve Pointed.{0} ≅ (underlying (fst NFin.{1} (nerve Pointed.{0})) : SSet.{1}) :=
  (fibreFstIso NFin.{1} (nerve Pointed.{0}) (NFin.pt 1)).symm

variable (P : Surface.{0} s → Prop) (hP : ∀ ⦃M N : Surface.{0} s⦄, (M ⟶ N) → P M → P N)

/-- The map from the ∞-category of surfaces to the product of the nerve of pointed finite
sets with the nerve of the category of pointed sets given by a property `P` of surfaces that
is inherited along morphisms: its first component is the structure map of the surfaces, and
its second component sends a family of surfaces to the pointed set of its members that have
the property, with a base point added. -/
noncomputable def Mfld2Op.pointedOfInvariant :
    (Mfld2Op.{0} s).1 ⟶ NFin.{1} ⊗ nerve Pointed.{0} :=
  lift (Mfld2Op.{0} s).2 (Mfld2Op.ofInvariant P hP ≫ nerveMap PropFam.toPointed)

/-- The map of a property lies over the nerve of pointed finite sets. -/
theorem Mfld2Op.pointedOfInvariant_comp_fst :
    Mfld2Op.pointedOfInvariant P hP ≫ fst NFin.{1} (nerve Pointed.{0}) = (Mfld2Op s).2 :=
  lift_fst _ _

/-- Between the underlying ∞-categories, the map of a property is the functor of the property
with values in truth values followed by the functor from truth values to pointed sets. -/
theorem underlyingMap_pointedOfInvariant_comp_inv :
    underlyingMap (Mfld2Op.pointedOfInvariant P hP) (Mfld2Op.pointedOfInvariant_comp_fst P hP) ≫
        pointedUnderlyingIso.inv =
      (underlying (Mfld2Op.{0} s).2).ι ≫ Mfld2Op.ofInvariant P hP ≫
        nerveMap PropFam.toPointed := by
  change underlyingMap _ _ ≫ (underlying (fst NFin.{1} (nerve Pointed.{0}))).ι ≫ snd _ _ = _
  rw [underlyingMap_ι_assoc]
  unfold Mfld2Op.pointedOfInvariant
  rw [lift_snd]

/-- The map of a property `P` sends a surface `M` to the pointed set of the one-member family
of the truth value `P M`. -/
theorem nerveEquiv_inv_app_underlyingMap_pointedOfInvariant
    (m : (underlying (Mfld2Op.{0} s).2 : SSet.{1}) _⦋0⦌) (M : Surface.{0} s)
    (hm : m.1 = Mfld2Op.pt M) :
    nerveEquiv (pointedUnderlyingIso.inv.app _ ((underlyingMap (Mfld2Op.pointedOfInvariant P hP)
        (Mfld2Op.pointedOfInvariant_comp_fst P hP)).app _ m)) =
      PropFam.toPointed.obj (PropFam.of fun _ : Fin 1 => P M) := by
  have h1 := congrArg (fun φ => φ.app (op ⦋0⦌) m) (underlyingMap_pointedOfInvariant_comp_inv P hP)
  refine (congrArg nerveEquiv h1).trans ?_
  change nerveEquiv ((nerveMap PropFam.toPointed).app _
    ((Mfld2Op.ofInvariant P hP).app _ m.1)) = _
  rw [hm, Mfld2Op.ofInvariant_app_pt]
  rfl

/-- If no disjoint union of model disks has the property `P`, the value of the map of `P` at a
disjoint union of model disks has one morphism at most to every pointed set. -/
theorem subsingleton_hom_pointedOfInvariant (b : Bool)
    (hd : ∀ N : Surface.{0} s, N.IsDiskUnion b → ¬ P N)
    (z : (underlying (Mfld2Op.{0} s).2 : SSet.{1}) _⦋0⦌)
    (hz : z.1 ∈ (Disk2Op.{0} s b).obj (op ⦋0⦌)) (B : Pointed.{0}) :
    Subsingleton (nerveEquiv (pointedUnderlyingIso.inv.app _
      ((underlyingMap (Mfld2Op.pointedOfInvariant P hP)
        (Mfld2Op.pointedOfInvariant_comp_fst P hP)).app _ z)) ⟶ B) := by
  obtain ⟨N, hN⟩ := Mfld2Op.exists_eq_pt z
  have hN' : N.IsDiskUnion b := by
    have h2 : Mfld2Op.pt N ∈ (Disk2Op.{0} s b).obj (op ⦋0⦌) := hN ▸ hz
    exact (vertex_mem_fullSubcomplex_iff _).1 h2 (0 : Fin 1)
  rw [nerveEquiv_inv_app_underlyingMap_pointedOfInvariant P hP z N hN]
  exact PropFam.subsingleton_toPointed_hom _ (fun _ => hd N hN') B

/-- If no disjoint union of model disks has the property `P`, the cocone that the map of `P`
makes on the disks over an object `m` is a weak colimit cocone: the vertex that it defines in
the slice under its diagram has an edge to every vertex, so that every cocone on the diagram
receives a morphism of cocones from it. -/
theorem exists_weak_cocone_pointedOfInvariant (b : Bool)
    (hd : ∀ N : Surface.{0} s, N.IsDiskUnion b → ¬ P N)
    (m : (underlying (Mfld2Op.{0} s).2 : SSet.{1}) _⦋0⦌) :
    ∃ (h : ((Disk2Op.{0} s b).preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
        (underlying (Mfld2Op.{0} s).2).ι) : SSet.{1}) ⊗ Δ[1] ⟶
          (underlying (fst NFin.{1} (nerve Pointed.{0})) : SSet.{1}))
      (x : (underlying (fst NFin.{1} (nerve Pointed.{0})) : SSet.{1}) _⦋0⦌),
      h ≫ (underlying (fst NFin.{1} (nerve Pointed.{0}))).ι =
        ((((Disk2Op.{0} s b).preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
          (underlying (Mfld2Op.{0} s).2).ι)).ι ▷ Δ[1]) ≫ altSliceOver.cocone m) ≫
            (underlying (Mfld2Op.{0} s).2).ι ≫ Mfld2Op.pointedOfInvariant P hP ∧
        x.1 = (Mfld2Op.pointedOfInvariant P hP).app _ m.1 ∧
        ∃ hx : ι₁ ≫ h = const x, ∀ z : (altSlice (ι₀ ≫ h)) _⦋0⦌,
          Nonempty (Edge (altSlice.coconeVertex h x hx) z) := by
  have hx : ι₁ ≫ ((((Disk2Op.{0} s b).preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
      (underlying (Mfld2Op.{0} s).2).ι)).ι ▷ Δ[1]) ≫ altSliceOver.cocone m) ≫
        underlyingMap (Mfld2Op.pointedOfInvariant P hP)
          (Mfld2Op.pointedOfInvariant_comp_fst P hP) =
      const ((underlyingMap (Mfld2Op.pointedOfInvariant P hP)
        (Mfld2Op.pointedOfInvariant_comp_fst P hP)).app _ m) := by
    rw [Category.assoc, ι₁_comp_assoc, reassoc_of% (altSliceOver.ι₁_cocone m), const_comp,
      comp_const]
  refine ⟨_, _, ?_, rfl, hx, fun z => ?_⟩
  · rw [Category.assoc, underlyingMap_ι]
  · refine altSlice.nonempty_edge_coconeVertex_of_subsingleton.{0, 1} pointedUnderlyingIso _ _ hx
      (fun k B => ?_) Pointed.nonempty_hom z
    have h0 : ι₀ ≫ ((((Disk2Op.{0} s b).preimage
        (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
          (underlying (Mfld2Op.{0} s).2).ι)).ι ▷ Δ[1]) ≫ altSliceOver.cocone m) ≫
            underlyingMap (Mfld2Op.pointedOfInvariant P hP)
              (Mfld2Op.pointedOfInvariant_comp_fst P hP) =
        ((Disk2Op.{0} s b).preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
          (underlying (Mfld2Op.{0} s).2).ι)).ι ≫ altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
            underlyingMap (Mfld2Op.pointedOfInvariant P hP)
              (Mfld2Op.pointedOfInvariant_comp_fst P hP) := by
      rw [Category.assoc, ι₀_comp_assoc, reassoc_of% (altSliceOver.ι₀_cocone m)]
    rw [h0]
    exact subsingleton_hom_pointedOfInvariant P hP b hd _ k.2 B

/-- If no disjoint union of model disks has the property `P` and a surface `M` has it, the
value at `M` of the map of `P` has two different morphisms to itself that agree after the
morphism that the map assigns to every morphism to `M` from a disjoint union of model disks:
the value at such a disjoint union has one morphism only to the value at `M`. -/
theorem exists_hom_ne_pointedOfInvariant (b : Bool)
    (hd : ∀ N : Surface.{0} s, N.IsDiskUnion b → ¬ P N)
    (m : (underlying (Mfld2Op.{0} s).2 : SSet.{1}) _⦋0⦌) (M : Surface.{0} s)
    (hm : m.1 = Mfld2Op.pt M) (hM : P M) :
    ∃ f g : nerveEquiv (pointedUnderlyingIso.inv.app _
        ((underlyingMap (Mfld2Op.pointedOfInvariant P hP)
          (Mfld2Op.pointedOfInvariant_comp_fst P hP)).app _ m)) ⟶
      nerveEquiv (pointedUnderlyingIso.inv.app _
        ((underlyingMap (Mfld2Op.pointedOfInvariant P hP)
          (Mfld2Op.pointedOfInvariant_comp_fst P hP)).app _ m)),
      (∀ (d : Pointed.{0}) (i : d ⟶ nerveEquiv (pointedUnderlyingIso.inv.app _
          ((underlyingMap (Mfld2Op.pointedOfInvariant P hP)
            (Mfld2Op.pointedOfInvariant_comp_fst P hP)).app _ m)))
        (ε : (underlying (Mfld2Op.{0} s).2 : SSet.{1}) _⦋1⦌),
        ((underlying (Mfld2Op.{0} s).2 : SSet.{1}).δ 1 ε).1 ∈ (Disk2Op.{0} s b).obj (op ⦋0⦌) →
        (underlying (Mfld2Op.{0} s).2 : SSet.{1}).δ 0 ε = m →
        pointedUnderlyingIso.inv.app _ ((underlyingMap (Mfld2Op.pointedOfInvariant P hP)
          (Mfld2Op.pointedOfInvariant_comp_fst P hP)).app _ ε) = ComposableArrows.mk₁ i →
        i ≫ f = i ≫ g) ∧ f ≠ g := by
  obtain ⟨f, g, hne⟩ : ∃ f g : nerveEquiv (pointedUnderlyingIso.inv.app _
      ((underlyingMap (Mfld2Op.pointedOfInvariant P hP)
        (Mfld2Op.pointedOfInvariant_comp_fst P hP)).app _ m)) ⟶
      nerveEquiv (pointedUnderlyingIso.inv.app _
        ((underlyingMap (Mfld2Op.pointedOfInvariant P hP)
          (Mfld2Op.pointedOfInvariant_comp_fst P hP)).app _ m)), f ≠ g := by
    rw [nerveEquiv_inv_app_underlyingMap_pointedOfInvariant P hP m M hm]
    exact PropFam.exists_toPointed_hom_ne _ hM
  refine ⟨f, g, fun d i ε hε _ hi => ?_, hne⟩
  have hd' : d = nerveEquiv (pointedUnderlyingIso.inv.app _
      ((underlyingMap (Mfld2Op.pointedOfInvariant P hP)
        (Mfld2Op.pointedOfInvariant_comp_fst P hP)).app _
          ((underlying (Mfld2Op.{0} s).2 : SSet.{1}).δ 1 ε))) := by
    rw [δ_naturality_apply, δ_naturality_apply, hi]
    rfl
  subst hd'
  have := subsingleton_hom_pointedOfInvariant P hP b hd _ hε
    (nerveEquiv (pointedUnderlyingIso.inv.app _
      ((underlyingMap (Mfld2Op.pointedOfInvariant P hP)
        (Mfld2Op.pointedOfInvariant_comp_fst P hP)).app _ m)))
  exact Subsingleton.elim _ _

end FactorizationHomology

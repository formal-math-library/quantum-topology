import Canon.Lemmas.AlgebraicGeometry.ReducedPointLocus
import Canon.Lemmas.AlgebraicGeometry.SurjectivePoints
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Points over the ground field

Let `X` be a scheme of finite type over an algebraically closed field `k`.  A constructible set of
points of `X` that contains all points over `k` is all of `X`.

## Main results

* `AlgebraicGeometry.exists_point_of_isConstructible`: constructible sets have points over `k`.
* `AlgebraicGeometry.isConstructible_range`: images of schemes of finite type are constructible.
* `AlgebraicGeometry.exists_field_lift`: points over fields lift after an extension of the field.
-/

universe u

open CategoryTheory Limits Opposite Topology MonoidalCategory

/-- A constructible set of a Jacobson space with a point has a closed one. -/
theorem Topology.IsConstructible.nonempty_inter_closedPoints {X : Type*} [TopologicalSpace X]
    [JacobsonSpace X] {s : Set X} (hs : IsConstructible s) (h : s.Nonempty) :
    (s ∩ closedPoints X).Nonempty := by
  induction s, hs using BooleanSubalgebra.closure_sdiff_sup_induction with
  | isSublattice => exact ⟨fun s hs t ht => ⟨hs.1.union ht.1, hs.2.union ht.2⟩,
      fun s hs t ht => ⟨hs.1.inter ht.1, hs.2.inter_isOpen ht.2 ht.1⟩⟩
  | bot_mem => exact ⟨isOpen_empty, .empty⟩
  | top_mem => exact ⟨isOpen_univ, .univ⟩
  | sdiff U hU V hV =>
    exact _root_.nonempty_inter_closedPoints h
      (hU.1.isLocallyClosed.inter hV.1.isClosed_compl.isLocallyClosed)
  | sup s _ t _ hs ht =>
    obtain h | h := Set.union_nonempty.1 h
    · exact (hs h).mono (Set.inter_subset_inter_left _ Set.subset_union_left)
    · exact (ht h).mono (Set.inter_subset_inter_left _ Set.subset_union_right)

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

/-- A point over a field lifts along a map that meets it, after an extension of the field. -/
theorem exists_field_lift {B Y : Over (Spec (.of k))} (b : B ⟶ Y) {K : Type u} [Field K]
    [Algebra k K] (y : (algSpec (.of k)).obj (op (.of k K)) ⟶ Y)
    (h : ¬ Disjoint (Set.range y.left) (Set.range b.left)) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (i : K →ₐ[k] L)
      (y' : (algSpec (.of k)).obj (op (.of k L)) ⟶ B),
        y' ≫ b = (algSpec (.of k)).map (CommAlgCat.ofHom i).op ≫ y := by
  have : Subsingleton ((algSpec (.of k)).obj (op (.of k K))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  obtain ⟨_, ⟨s, rfl⟩, t, ht⟩ := Set.not_disjoint_iff.1 h
  obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback
    ((IsPullback.of_hasPullback b y).map (Over.forget _)) t s ht
  obtain ⟨-, L, _, _, i, x, hx⟩ := Scheme.exists_schemePoints_extension
    (fun _ : Unit => pullback.snd b y) (fun _ => ⟨⟨⟩, z, Subsingleton.elim _ _⟩) K (𝟙 _)
  let x' : (algSpec (.of k)).obj (op (.of k L)) ⟶ pullback b y := x
  have hx' : x' ≫ pullback.snd b y = (algSpec (.of k)).map (CommAlgCat.ofHom i).op :=
    Eq.trans hx (Category.comp_id ((algSpec (.of k)).map (CommAlgCat.ofHom i).op))
  exact ⟨L, _, _, i, x' ≫ pullback.fst b y, by
    rw [Category.assoc, pullback.condition, reassoc_of% hx']⟩

/-- Images of maps of finite type are constructible. -/
theorem isConstructible_range {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] (f : X ⟶ Y) :
    IsConstructible (Set.range f.left) := by
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have : IsNoetherian Y.left := {}
  have : LocallyOfFiniteType (f.left ≫ Y.hom) := Over.w f ▸ inferInstance
  have : QuasiCompact (f.left ≫ Y.hom) := Over.w f ▸ inferInstance
  have : LocallyOfFiniteType f.left := locallyOfFiniteType_of_comp _ Y.hom
  have : QuasiCompact f.left := .of_comp _ Y.hom
  exact Set.image_univ ▸ f.left.isConstructible_image .univ

variable [IsAlgClosed k]

/-- A constructible set with a point has one over the ground field. -/
theorem exists_point_of_isConstructible {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
    {s : Set X.left} (hs : IsConstructible s) {x : X.left} (hx : x ∈ s) :
    ∃ z : 𝟙_ (Over (Spec (.of k))) ⟶ X, Set.range z.left ⊆ s := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨y, hy, hy'⟩ := hs.nonempty_inter_closedPoints ⟨x, hx⟩
  refine ⟨Over.homMk (pointOfClosedPoint X.hom y hy') (pointOfClosedPoint_comp X.hom y hy'), ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (pointOfClosedPoint_apply X.hom y hy' t).symm ▸ hy

/-- **Points over the ground field suffice** to see that the points off an open lie in a subscheme
`C` or over the images of finitely many schemes `B` and off a subscheme `A`. -/
theorem mem_of_forall_point {X Γ A C : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [LocallyOfFiniteType Γ.hom] [QuasiCompact Γ.hom]
    (γ : X ⟶ Γ) {O : X.left.Opens} {ι : Type*} [Finite ι] {B : ι → Over (Spec (.of k))}
    [∀ i, LocallyOfFiniteType (B i).hom] [∀ i, QuasiCompact (B i).hom] (b : ∀ i, B i ⟶ Γ)
    (a : A ⟶ Γ) [IsImmersion a.left] (c : C ⟶ X) [IsImmersion c.left]
    (hk : ∀ z : 𝟙_ (Over (Spec (.of k))) ⟶ X, ¬ Set.range z.left ⊆ O →
      (∃ y, y ≫ c = z) ∨ (∃ i, ∃ y : 𝟙_ _ ⟶ B i, y ≫ b i = z ≫ γ) ∧ ¬ ∃ y, y ≫ a = z ≫ γ)
    (x : X.left) : x ∈ O ∨ x ∈ Set.range c.left ∨
      (∃ i, γ.left x ∈ Set.range (b i).left) ∧ γ.left x ∉ Set.range a.left := by
  by_contra hx
  simp only [not_or, not_and_or, not_exists, not_not] at hx
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsNoetherian X.left := {}
  have hs : IsConstructible ((O : Set X.left)ᶜ ∩ ((Set.range c.left)ᶜ ∩
      ((⋂ i, γ.left ⁻¹' (Set.range (b i).left)ᶜ) ∪ γ.left ⁻¹' Set.range a.left))) := by
    have hl {s : Set X.left} (h : IsLocallyClosed s) : IsConstructible s := by
      obtain ⟨U, Z, hU, hZ, rfl⟩ := h
      exact ((TopologicalSpace.NoetherianSpace.isCompact U).isConstructible hU).inter
        (.of_compl ((TopologicalSpace.NoetherianSpace.isCompact Zᶜ).isConstructible
          hZ.isOpen_compl))
    exact (hl O.2.isLocallyClosed).compl.inter ((hl c.left.isLocallyClosed_range).compl.inter
      (.union (.iInter fun i => γ.left.isConstructible_preimage (isConstructible_range (b i)).compl)
        (hl (a.left.isLocallyClosed_range.preimage γ.left.continuous))))
  obtain ⟨z, hz⟩ := exists_point_of_isConstructible hs (x := x) (by simpa using hx)
  let t : (𝟙_ (Over (Spec (.of k)))).left := Classical.arbitrary (PrimeSpectrum k)
  obtain ⟨h₁, h₂, h₃⟩ := hz ⟨t, rfl⟩
  obtain ⟨y, rfl⟩ | ⟨⟨i, y, hi⟩, ha⟩ := hk z fun h => h₁ (h ⟨t, rfl⟩)
  · exact h₂ ⟨y.left t, rfl⟩
  · obtain h₃ | h₃ := h₃
    · exact Set.mem_iInter.1 h₃ i ⟨y.left t, congrArg (fun g : 𝟙_ _ ⟶ Γ => g.left t) hi⟩
    · have : IsReduced (𝟙_ (Over (Spec (.of k)))).left :=
        inferInstanceAs (IsReduced (Spec (.of k)))
      have : Subsingleton (𝟙_ (Over (Spec (.of k)))).left :=
        inferInstanceAs (Subsingleton (PrimeSpectrum k))
      refine ha (exists_lift_over_of_range_subset a _ ?_)
      rintro _ ⟨t', rfl⟩
      exact Subsingleton.elim t t' ▸ h₃

end AlgebraicGeometry

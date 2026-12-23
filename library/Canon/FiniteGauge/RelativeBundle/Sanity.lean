/-
Tests for the bundles on a space with the restriction along a map identified with a given
bundle.
-/
import Canon.FiniteGauge.RelativeBundle
import Canon.Lemmas.CategoryTheory.CostructuredArrowCore
import Canon.Lemmas.CategoryTheory.CostructuredArrowFibre
import Canon.Lemmas.FiniteGauge.BoundaryValue

/-!
# Tests for the bundles with a given boundary value

* `FiniteGauge.RelativeBundle`, for any map `f : Y → X`: the objects are the pairs of a bundle
  on `X` and an isomorphism from its pull-back along `f` to the given bundle; the morphisms are
  the isomorphisms of bundles compatible with these.  As every morphism of principal bundles is
  invertible, forgetting that they are isomorphisms is an equivalence onto the comma category
  of the pull-back functor.  The automorphism group of an object is the kernel of the
  restriction homomorphism from the automorphisms of the bundle to those of its pull-back; its
  elements are trivial over the components of `X` that meet the image of `f`.
* Change of the boundary value: an isomorphism of the given bundles induces an equivalence of
  the categories, which carries `⟨P, θ⟩` to `⟨P, ψ ∘ θ⟩` and preserves the automorphism groups,
  so the measure.
* The bundles over which there is an object are those whose restriction is isomorphic to the
  given bundle `Q`.  The automorphisms of `Q` act on the objects over a bundle `P`, an
  automorphism `φ` carrying `⟨P, θ⟩` to `⟨P, φ ∘ θ⟩`: the action is transitive on their
  classes, the stabiliser of a class is the image of the automorphisms of `P`, and so
  `#Aut P * #{classes over P} = #Aut ⟨P, θ⟩ * #Aut Q`; as measures, the measure of `P` is the
  volume of the fibre over `P` times the measure of `Q`.  These are the counterparts, for the
  map that forgets the identification, of the four parts of the source's lemma on the gluing
  map.
* The pull-back along `f` is an equivalence of groupoids exactly when, over every bundle on
  `Y`, there is an object and exactly one morphism between any two objects; so it is for the
  identity map, where the boundary is the whole space.
* The empty boundary: these are the bundles on `X` with all their isomorphisms, the same
  classes and the same automorphism groups.
* The source's case.  When the incoming end of a bordism is empty, its outgoing end is the
  whole boundary of the manifold, and the automorphisms are those of the bundle that fix every
  point over the boundary.  Over a connected bordism with empty outgoing end the automorphism
  group of an object is the group of the elements that commute with the holonomy.
* The circle, a closed bordism: the classes correspond to the conjugacy classes of the group,
  and the automorphism group of an object is the group of the elements that commute with its
  holonomy.
* The interval.  With the end point `1` as boundary it has one class, without automorphisms,
  although the automorphism group of the bundle alone is the group: some automorphism of the
  bundle is not one of the pair.  With the empty boundary the automorphism group of every
  object is the group.  With both end points as boundary, and a group with more than one
  element, every object has another one over the same bundle that is not isomorphic to it.
* Finiteness.  For a finite group and a compact bordism the automorphism groups are finite and
  the classes are finitely many.
-/

namespace FiniteGauge

universe u v

open CategoryTheory PrincipalBundleB

open scoped Manifold

section General

variable {Γ : Type v} [Group Γ] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (ι : C(Y, X)) (Q : PrincipalBundleB Γ Y)

/-- Groupoid. Every morphism of bundles on `X` with an identification of the restriction along
`ι` is invertible. -/
theorem RelativeBundle.isGroupoid : IsGroupoid (RelativeBundle ι Q) :=
  CostructuredArrow.isGroupoid_core _ _

/-- Objects. The objects are the pairs of a bundle `P` on `X` and an isomorphism `θ` from the
restriction of `P`, its pull-back along `ι`, to `Q`. -/
theorem RelativeBundle.exists_equiv_sigma :
    ∃ e : RelativeBundle ι Q ≃ Σ P : PrincipalBundleB Γ X, (P.pullback ι ≅ Q),
      ∀ a : RelativeBundle ι Q, e a = ⟨a.left.of, a.hom.iso⟩ :=
  ⟨⟨fun a => ⟨a.left.of, a.hom.iso⟩,
    fun p => CostructuredArrow.mkCore (pullbackFunctor Γ ι) p.2,
    fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

/-- **Isomorphisms or morphisms.**  Every morphism of principal bundles is invertible, so the
identifications and the morphisms may as well be any morphisms of bundles: forgetting that they
are invertible is an equivalence onto the comma category of the restriction functor over `Q`,
whose objects are the pairs of a bundle `P` on `X` and a morphism from the restriction of `P`
to `Q`. -/
theorem RelativeBundle.exists_equivalence_costructuredArrow :
    ∃ E : RelativeBundle ι Q ≌ CostructuredArrow (pullbackFunctor Γ ι) Q,
      ∀ a : RelativeBundle ι Q,
        E.functor.obj a = CostructuredArrow.mk (S := pullbackFunctor Γ ι) a.hom.iso.hom :=
  ⟨(CostructuredArrow.ofCore (pullbackFunctor Γ ι) Q).asEquivalence, fun _ => rfl⟩

variable {ι Q}

/-- Morphisms. A morphism from `(P, θ)` to `(P', θ')` is an isomorphism `φ : P ≅ P'` of bundles
on `X` such that `θ'` composed with the restriction of `φ` is `θ`. -/
theorem RelativeBundle.exists_hom_equiv_subtype (a b : RelativeBundle ι Q) :
    ∃ e : (a ⟶ b) ≃
        {φ : a.left.of ≅ b.left.of // φ.hom.pullback ι ≫ b.hom.iso.hom = a.hom.iso.hom},
      ∀ f : a ⟶ b, (e f).1 = f.left.iso :=
  ⟨⟨fun f => ⟨f.left.iso, CostructuredArrow.w_core f⟩,
    fun φ => CostructuredArrow.homMkCore φ.1 φ.2,
    fun _ => CostructuredArrow.hom_ext_core _ _ rfl, fun _ => rfl⟩, fun _ => rfl⟩

/-- Automorphisms. The endomorphisms of `(P, θ)` are the automorphisms of `P` whose restriction
along `ι` is the identity. -/
theorem RelativeBundle.exists_hom_left_eq_iff (a : RelativeBundle ι Q)
    (φ : a.left.of ≅ a.left.of) :
    (∃ f : a ⟶ a, f.left.iso = φ) ↔ φ.hom.pullback ι = 𝟙 (a.left.of.pullback ι) := by
  have h : φ.hom.pullback ι ≫ a.hom.iso.hom = a.hom.iso.hom ↔
      φ.hom.pullback ι = 𝟙 (a.left.of.pullback ι) :=
    ⟨fun h => (cancel_mono a.hom.iso.hom).1 (h.trans (Category.id_comp _).symm),
      fun h => by rw [h]; exact Category.id_comp _⟩
  rw [← h]
  exact ⟨fun ⟨f, hf⟩ => hf ▸ CostructuredArrow.w_core f,
    fun h => ⟨CostructuredArrow.homMkCore φ h, rfl⟩⟩

/-- A morphism is determined by its morphism of bundles on `X`. -/
theorem RelativeBundle.hom_ext_left {a b : RelativeBundle ι Q} (f g : a ⟶ b)
    (h : f.left.iso.hom = g.left.iso.hom) : f = g :=
  CostructuredArrow.hom_ext_core _ _ h

/-- **Automorphisms.**  The automorphism group of `(P, θ)` is the group of the automorphisms
of `P` that restrict to the identity along `ι`: the kernel of the restriction homomorphism from
the automorphisms of `P` to the automorphisms of the restriction of `P`. -/
theorem RelativeBundle.exists_aut_mulEquiv_ker (a : RelativeBundle ι Q) :
    ∃ e : Aut a ≃* ((pullbackFunctor Γ ι).mapAut a.left.of).ker,
      ∀ α : Aut a, (e α : Aut a.left.of).hom = α.hom.left.iso.hom := by
  have key : ∀ a : CostructuredArrow (pullbackFunctor Γ ι).core (Core.mk Q),
      ∃ e : Aut a ≃* ((pullbackFunctor Γ ι).mapAut a.left.of).ker,
        ∀ α : Aut a, (e α : Aut a.left.of).hom = α.hom.left.iso.hom := fun a => by
    obtain ⟨e, he⟩ := BoundaryValue.exists_aut_mulEquiv_ker
      ((CostructuredArrow.ofCore (pullbackFunctor Γ ι) Q).obj a)
    exact ⟨(CostructuredArrow.autMulEquivOfCore (pullbackFunctor Γ ι) Q a).trans e,
      fun α => he _⟩
  exact key a

/-- **Components that meet the boundary.**  An automorphism of `(P, θ)` is trivial over the
components of `X` that meet the image of `ι`: it fixes every point of `P` that lies over the
connected component of a point `ι y`. -/
theorem RelativeBundle.hom_left_apply_eq (a : RelativeBundle ι Q) (f : a ⟶ a) (y : Y)
    (p : a.left.of.TotalSpace) (hp : a.left.of.proj p ∈ connectedComponent (ι y)) :
    f.left.iso.hom.toFun p = p :=
  BoundaryValue.hom_left_apply_eq ((CostructuredArrow.ofCore (pullbackFunctor Γ ι) Q).obj a)
    ((CostructuredArrow.ofCore (pullbackFunctor Γ ι) Q).map f) y p hp

/-- **Change of the boundary value.**  An isomorphism `ψ` from `Q'` to `Q` induces an
equivalence from the bundles with boundary value `Q'` to those with boundary value `Q`, which
sends `(P, θ)` to `(P, ψ ∘ θ)`.  It preserves the measure: the two objects have isomorphic
automorphism groups. -/
theorem RelativeBundle.exists_equivalence_of_iso {Q' : PrincipalBundleB Γ Y} (ψ : Q' ≅ Q) :
    ∃ e : RelativeBundle ι Q' ≌ RelativeBundle ι Q,
      (∀ a : RelativeBundle ι Q',
        e.functor.obj a = CostructuredArrow.mk (S := (pullbackFunctor Γ ι).core) (Y := a.left)
          (CoreHom.mk (a.hom.iso ≪≫ ψ))) ∧
      ∀ a : RelativeBundle ι Q', Nonempty (Aut a ≃* Aut (e.functor.obj a)) :=
  ⟨CostructuredArrow.mapIso (Core.isoMk ψ), fun _ => rfl,
    fun a => ⟨(CostructuredArrow.mapIso
      (Core.isoMk ψ)).fullyFaithfulFunctor.autMulEquivOfFullyFaithful a⟩⟩

/-- **Which bundles occur.**  A bundle on `X` underlies an object exactly when its restriction
along `ι` is isomorphic to `Q`: the map that forgets the identification is onto the bundles
whose restriction is isomorphic to `Q`. -/
theorem RelativeBundle.exists_left_of_eq_iff (P : PrincipalBundleB Γ X) :
    (∃ a : RelativeBundle ι Q, a.left.of = P) ↔ Nonempty (P.pullback ι ≅ Q) :=
  ⟨fun ⟨a, h⟩ => h ▸ ⟨a.hom.iso⟩,
    fun ⟨θ⟩ => ⟨CostructuredArrow.mkCore (pullbackFunctor Γ ι) θ, rfl⟩⟩

/-- **The action of the automorphisms of `Q`: the stabiliser.**  An automorphism `φ` of `Q`
carries `(P, θ)` to `(P, φ ∘ θ)`.  The two are isomorphic exactly when `φ` comes from an
automorphism `α` of `P`, as `θ ∘ α|Y ∘ θ⁻¹`: the stabiliser of the class of `(P, θ)` is the
image of the automorphisms of `P` in those of `Q` that `θ` determines. -/
theorem RelativeBundle.isIsomorphic_mk_trans_iff (a : RelativeBundle ι Q) (φ : Q ≅ Q) :
    IsIsomorphic a (CostructuredArrow.mk (S := (pullbackFunctor Γ ι).core) (Y := a.left)
        (CoreHom.mk (a.hom.iso ≪≫ φ))) ↔
      ∃ α : a.left.of ≅ a.left.of,
        a.hom.iso.inv ≫ α.hom.pullback ι ≫ a.hom.iso.hom = φ.hom := by
  have key : ∀ a : CostructuredArrow (pullbackFunctor Γ ι).core (Core.mk Q),
      IsIsomorphic a (CostructuredArrow.mk (S := (pullbackFunctor Γ ι).core) (Y := a.left)
          (CoreHom.mk (a.hom.iso ≪≫ φ))) ↔
        ∃ α : a.left.of ≅ a.left.of,
          a.hom.iso.inv ≫ α.hom.pullback ι ≫ a.hom.iso.hom = φ.hom := fun a => by
    have := CostructuredArrow.isGroupoid_core (pullbackFunctor Γ ι) Q
    constructor
    · rintro ⟨e⟩
      exact ⟨e.inv.left.iso, (Iso.inv_comp_eq a.hom.iso).2 (CostructuredArrow.w_core e.inv)⟩
    · rintro ⟨α, h⟩
      exact ⟨(asIso (CostructuredArrow.homMkCore
        (a := CostructuredArrow.mk (S := (pullbackFunctor Γ ι).core) (Y := a.left)
          (CoreHom.mk (a.hom.iso ≪≫ φ))) (b := a) α
        ((Iso.inv_comp_eq a.hom.iso).1 h))).symm⟩
  exact key a

/-- **The action of the automorphisms of `Q` is transitive over a bundle.**  Every object
`(P', θ')` whose bundle is isomorphic to the bundle `P` of `(P, θ)` is isomorphic to
`(P, φ ∘ θ)` for an automorphism `φ` of `Q`. -/
theorem RelativeBundle.exists_isIsomorphic_mk_trans (a b : RelativeBundle ι Q)
    (e : b.left.of ≅ a.left.of) :
    ∃ φ : Q ≅ Q, IsIsomorphic b (CostructuredArrow.mk (S := (pullbackFunctor Γ ι).core)
      (Y := a.left) (CoreHom.mk (a.hom.iso ≪≫ φ))) :=
  CostructuredArrow.exists_isIsomorphic_mkCoreTrans (pullbackFunctor Γ ι) a.hom.iso b e

/-- **The count of the fibre.**  For an object `(P, θ)`, the order of the automorphism group
of `P`, times the number of the classes of the objects whose bundle is isomorphic to `P`, is
the order of the automorphism group of `(P, θ)` times the order of the automorphism group of
`Q`: `#Aut P = #Aut (P, θ) * #Aut Q / #g⁻¹(P)` for the map `g` that forgets the
identification. -/
theorem RelativeBundle.card_aut_mul_card_fibre (a : RelativeBundle ι Q) :
    Nat.card (Aut a.left.of) *
        Nat.card {c : Quotient (isIsomorphicSetoid (RelativeBundle ι Q)) //
          Nonempty (c.out.left.of ≅ a.left.of)} =
      Nat.card (Aut a) * Nat.card (Aut Q) :=
  CostructuredArrow.card_aut_mul_card_fibre (pullbackFunctor Γ ι) a.hom.iso

/-- **The measure of the fibre.**  When the automorphism groups of `P` and of `Q` are finite,
the measure `1 / #Aut P` of the class of `P` is the volume of the fibre over it, the sum of
`1 / #Aut (P', θ')` over the classes of the objects whose bundle is isomorphic to `P`, times
the measure `1 / #Aut Q` of `Q`. -/
theorem RelativeBundle.inv_card_aut_eq_finsum_mul (a : RelativeBundle ι Q)
    [Finite (Aut a.left.of)] [Finite (Aut Q)] :
    (Nat.card (Aut a.left.of) : ℚ)⁻¹ =
      (∑ᶠ c : {c : Quotient (isIsomorphicSetoid (RelativeBundle ι Q)) //
          Nonempty (c.out.left.of ≅ a.left.of)}, (Nat.card (Aut c.1.out) : ℚ)⁻¹) *
        (Nat.card (Aut Q) : ℚ)⁻¹ :=
  CostructuredArrow.inv_card_aut_eq_finsum_mul (pullbackFunctor Γ ι) a.hom.iso

variable (ι) in
/-- **When the restriction is an equivalence.**  The pull-back along `ι` is an equivalence from
the groupoid of the bundles on `X` to the groupoid of the bundles on `Y` if and only if over
every bundle `Q` on `Y` there is a bundle on `X` with an identification of its restriction with
`Q`, and exactly one morphism between any two of them. -/
theorem RelativeBundle.isEquivalence_pullbackFunctor_iff :
    (pullbackFunctor Γ ι).IsEquivalence ↔
      ∀ Q : PrincipalBundleB Γ Y, Nonempty (RelativeBundle ι Q) ∧
        ∀ a b : RelativeBundle ι Q, Nonempty (Unique (a ⟶ b)) := by
  rw [BoundaryValue.isEquivalence_pullbackFunctor_iff]
  refine forall_congr' fun Q => and_congr
    (CostructuredArrow.nonempty_core_iff (pullbackFunctor Γ ι) Q).symm
    ⟨fun h a b => (CostructuredArrow.nonempty_unique_hom_ofCore_iff _ Q a b).2 (h _ _),
      fun h a' b' => ?_⟩
  obtain ⟨a, rfl⟩ := CostructuredArrow.exists_ofCore_obj_eq (pullbackFunctor Γ ι) Q a'
  obtain ⟨b, rfl⟩ := CostructuredArrow.exists_ofCore_obj_eq (pullbackFunctor Γ ι) Q b'
  exact (CostructuredArrow.nonempty_unique_hom_ofCore_iff _ Q a b).1 (h a b)

/-- **The identity map.**  When the boundary is the whole space, a bundle with boundary value
`Q` is `Q`: there is an object over every `Q`, and exactly one morphism between any two. -/
theorem RelativeBundle.nonempty_unique_hom_id (Q : PrincipalBundleB Γ X) :
    Nonempty (RelativeBundle (ContinuousMap.id X) Q) ∧
      ∀ a b : RelativeBundle (ContinuousMap.id X) Q, Nonempty (Unique (a ⟶ b)) :=
  ⟨(CostructuredArrow.nonempty_core_iff _ Q).2 (BoundaryValue.nonempty_unique_hom_id Q).1,
    fun a b => (CostructuredArrow.nonempty_unique_hom_ofCore_iff _ Q a b).2
      ((BoundaryValue.nonempty_unique_hom_id Q).2 _ _)⟩

/-- **Empty boundary.**  When `Y` is empty nothing is fixed: every bundle on `X` occurs. -/
theorem RelativeBundle.exists_left_eq_of_isEmpty [IsEmpty Y] (Q : PrincipalBundleB Γ Y)
    (P : PrincipalBundleB Γ X) : ∃ a : RelativeBundle ι Q, a.left.of = P := by
  obtain ⟨b, hb⟩ := BoundaryValue.exists_left_eq_of_isEmpty (ι := ι) Q P
  obtain ⟨a, rfl⟩ := CostructuredArrow.exists_ofCore_obj_eq (pullbackFunctor Γ ι) Q b
  exact ⟨a, hb⟩

/-- **Empty boundary.**  The morphisms are all the isomorphisms of bundles on `X`. -/
theorem RelativeBundle.exists_hom_left_eq_of_isEmpty [IsEmpty Y] (a b : RelativeBundle ι Q)
    (φ : a.left.of ≅ b.left.of) : ∃ f : a ⟶ b, f.left.iso = φ := by
  obtain ⟨f, hf⟩ := (CostructuredArrow.exists_left_iso_hom_eq_iff (pullbackFunctor Γ ι) Q a b
    φ.hom).2 (BoundaryValue.exists_hom_left_eq_of_isEmpty
      ((CostructuredArrow.ofCore (pullbackFunctor Γ ι) Q).obj a)
      ((CostructuredArrow.ofCore (pullbackFunctor Γ ι) Q).obj b) φ.hom)
  exact ⟨f, Iso.ext hf⟩

/-- **Empty boundary.**  The automorphism group of a bundle with the empty identification is
the automorphism group of the bundle. -/
theorem RelativeBundle.exists_aut_mulEquiv_of_isEmpty [IsEmpty Y] (a : RelativeBundle ι Q) :
    ∃ e : Aut a ≃* Aut a.left.of, ∀ α : Aut a, (e α).hom = α.hom.left.iso.hom := by
  have key : ∀ a : CostructuredArrow (pullbackFunctor Γ ι).core (Core.mk Q),
      ∃ e : Aut a ≃* Aut a.left.of, ∀ α : Aut a, (e α).hom = α.hom.left.iso.hom := fun a => by
    obtain ⟨e, he⟩ := BoundaryValue.exists_aut_mulEquiv_of_isEmpty
      ((CostructuredArrow.ofCore (pullbackFunctor Γ ι) Q).obj a)
    exact ⟨(CostructuredArrow.autMulEquivOfCore (pullbackFunctor Γ ι) Q a).trans e,
      fun α => he _⟩
  exact key a

/-- **Empty boundary.**  The isomorphism classes are those of the bundles on `X`: sending
`(P, θ)` to `P` is a bijection between the classes. -/
theorem RelativeBundle.exists_isoClass_equiv_of_isEmpty [IsEmpty Y] :
    ∃ e : Quotient (isIsomorphicSetoid (RelativeBundle ι Q)) ≃
        Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)),
      ∀ a : RelativeBundle ι Q, e (Quotient.mk _ a) = Quotient.mk _ a.left.of := by
  obtain ⟨e₁, h₁⟩ := CostructuredArrow.exists_isoClass_equiv_ofCore (pullbackFunctor Γ ι) Q
  obtain ⟨e₂, h₂⟩ := BoundaryValue.exists_isoClass_equiv_of_isEmpty (ι := ι) (Q := Q)
  exact ⟨e₁.trans e₂, fun a => (congrArg e₂ (h₁ a)).trans (h₂ _)⟩

end General

section Bordism

variable {Γ : Type v} [Group Γ] {m : ℕ} {Y₀ Y₁ : BordismB.ClosedOrientedManifold m}
  {W : BordismB Y₀ Y₁} {Q : PrincipalBundleB Γ Y₁.carrier}

/-- **Empty outgoing end, connected bordism.**  The automorphism group of an object is the
group of the elements of `Γ` that commute with the holonomy of its bundle, at any point `e` of
the bundle: an automorphism corresponds to the element by which it moves `e`. -/
theorem RelativeBundle.exists_aut_mulEquiv_centralizer_of_isEmpty [IsEmpty Y₁.carrier]
    [PathConnectedSpace W.carrier] (a : RelativeBundle W.outEnd Q) {x : W.carrier}
    (e : a.left.of.proj ⁻¹' {x}) :
    ∃ ψ : Aut a ≃* Subgroup.centralizer (Set.range (a.left.of.holonomy e)),
      ∀ α : Aut a,
        MulOpposite.op (ψ α : Γ) • (e : a.left.of.TotalSpace) = α.hom.left.iso.hom.toFun e := by
  have key : ∀ (a : CostructuredArrow (pullbackFunctor Γ W.outEnd).core (Core.mk Q))
      (e : a.left.of.proj ⁻¹' {x}),
      ∃ ψ : Aut a ≃* Subgroup.centralizer (Set.range (a.left.of.holonomy e)),
        ∀ α : Aut a, MulOpposite.op (ψ α : Γ) • (e : a.left.of.TotalSpace) =
          α.hom.left.iso.hom.toFun e := fun a e => by
    obtain ⟨ψ, hψ⟩ := BoundaryValue.exists_aut_mulEquiv_centralizer_of_isEmpty
      ((CostructuredArrow.ofCore (pullbackFunctor Γ W.outEnd) Q).obj a) e
    exact ⟨(CostructuredArrow.autMulEquivOfCore (pullbackFunctor Γ W.outEnd) Q a).trans ψ,
      fun α => hψ _⟩
  exact key a e

/-- **Empty incoming end: the source's case.**  When the incoming end of the bordism is empty,
its outgoing end is the whole boundary of the manifold, and the automorphisms of `(P, θ)` are
the automorphisms of `P` that fix every point of `P` over the boundary. -/
theorem RelativeBundle.exists_hom_left_eq_iff_of_isEmpty [IsEmpty Y₀.carrier]
    (a : RelativeBundle W.outEnd Q) (φ : a.left.of ≅ a.left.of) :
    Set.range W.outEnd = (𝓡∂ (m + 1)).boundary W.carrier ∧
      ((∃ f : a ⟶ a, f.left.iso = φ) ↔
        ∀ p : a.left.of.TotalSpace, a.left.of.proj p ∈ (𝓡∂ (m + 1)).boundary W.carrier →
          φ.hom.toFun p = p) := by
  refine ⟨BoundaryValue.range_outEnd_eq_boundary_of_isEmpty W, Iff.trans (Iff.trans ?_
    (CostructuredArrow.exists_left_iso_hom_eq_iff (pullbackFunctor Γ W.outEnd) Q a a φ.hom))
    (BoundaryValue.exists_hom_left_eq_iff_of_isEmpty
      ((CostructuredArrow.ofCore (pullbackFunctor Γ W.outEnd) Q).obj a) φ.hom)⟩
  exact ⟨fun ⟨f, hf⟩ => ⟨f, congrArg Iso.hom hf⟩, fun ⟨f, hf⟩ => ⟨f, Iso.ext hf⟩⟩

/-- **The interval.**  On the interval, a bordism from the point to itself, there is a bundle
with an identification of its restriction to the end point `1` with any bundle `Q` over the
point. -/
theorem RelativeBundle.nonempty_interval (Q : PrincipalBundleB Γ BordismB.point.carrier) :
    Nonempty (RelativeBundle BordismB.interval.outEnd Q) :=
  (CostructuredArrow.nonempty_core_iff _ Q).2 (BoundaryValue.nonempty_interval Q)

/-- **The interval.**  On the interval, a connected bordism that meets its outgoing end, any
two bundles with an identification of the restriction to the end point `1` are isomorphic, by
exactly one morphism: there is one isomorphism class, and it has no automorphism other than
the identity, although the automorphism group of the bundle on the interval is the group `Γ`. -/
theorem RelativeBundle.nonempty_unique_hom_interval
    {Q : PrincipalBundleB Γ BordismB.point.carrier}
    (a b : RelativeBundle BordismB.interval.outEnd Q) :
    Nonempty (Unique (a ⟶ b)) :=
  (CostructuredArrow.nonempty_unique_hom_ofCore_iff _ Q a b).2
    (BoundaryValue.nonempty_unique_hom_interval _ _)

/-- On the interval the automorphism group of the bundle alone is the group `Γ`: fixing the
restriction to the outgoing end is what removes the automorphisms. -/
theorem RelativeBundle.nonempty_aut_left_mulEquiv_interval
    {Q : PrincipalBundleB Γ BordismB.point.carrier}
    (a : RelativeBundle BordismB.interval.outEnd Q) :
    Nonempty (Aut a.left.of ≃* Γ) :=
  BoundaryValue.nonempty_aut_left_mulEquiv_interval
    ((CostructuredArrow.ofCore (pullbackFunctor Γ BordismB.interval.outEnd) Q).obj a)

/-- **The interval: an automorphism of the bundle that is not one of the pair.**  For a group
with more than one element, the bundle `P` of an object `(P, θ)` on the interval has an
automorphism that does not come from a morphism of `(P, θ)`: it does not restrict to the
identity over the end point `1`. -/
theorem RelativeBundle.exists_hom_left_ne_interval [Nontrivial Γ]
    {Q : PrincipalBundleB Γ BordismB.point.carrier}
    (a : RelativeBundle BordismB.interval.outEnd Q) :
    ∃ φ : a.left.of ≅ a.left.of, ¬ ∃ f : a ⟶ a, f.left.iso = φ := by
  obtain ⟨φ, hφ⟩ := BoundaryValue.exists_hom_left_ne_interval
    ((CostructuredArrow.ofCore (pullbackFunctor Γ BordismB.interval.outEnd) Q).obj a)
  let φ' : a.left.of ⟶ a.left.of := φ
  have : IsIso φ' := IsGroupoid.all_isIso φ'
  exact ⟨asIso φ', fun ⟨f, hf⟩ => hφ
    ⟨(CostructuredArrow.ofCore (pullbackFunctor Γ BordismB.interval.outEnd) Q).map f,
      congrArg Iso.hom hf⟩⟩

/-- **The interval with both end points incoming.**  Read as a bordism from its two end points
to the empty manifold, the interval has an empty outgoing end, so nothing is held fixed: there
is an object, any two objects are isomorphic, and the automorphism group of every object is
the group `Γ`, a non-trivial automorphism group when the group is not trivial.  The incoming
end is not held fixed. -/
theorem RelativeBundle.aut_mulEquiv_bendOut_interval
    (Q : PrincipalBundleB Γ (BordismB.ClosedOrientedManifold.empty 0).carrier) :
    Nonempty (RelativeBundle BordismB.interval.bendOut.outEnd Q) ∧
      (∀ a b : RelativeBundle BordismB.interval.bendOut.outEnd Q, IsIsomorphic a b) ∧
      ∀ a : RelativeBundle BordismB.interval.bendOut.outEnd Q, Nonempty (Aut a ≃* Γ) := by
  obtain ⟨h₁, h₂, h₃⟩ := BoundaryValue.aut_mulEquiv_bendOut_interval (Γ := Γ) Q
  have key : ∀ a : CostructuredArrow
      (pullbackFunctor Γ BordismB.interval.bendOut.outEnd).core (Core.mk Q),
      Nonempty (Aut a ≃* Γ) := fun a => by
    obtain ⟨e⟩ := h₃
      ((CostructuredArrow.ofCore (pullbackFunctor Γ BordismB.interval.bendOut.outEnd) Q).obj a)
    exact ⟨(CostructuredArrow.autMulEquivOfCore _ Q a).trans e⟩
  exact ⟨(CostructuredArrow.nonempty_core_iff _ Q).2 h₁,
    fun a b => (CostructuredArrow.isIsomorphic_ofCore_iff _ Q a b).1 (h₂ _ _), key⟩

/-- **The circle.**  On the circle, a closed bordism between empty manifolds, the isomorphism
classes correspond to the conjugacy classes of the group: the holonomy around the circle, up
to conjugation.  For a group with more than one element there are objects that are not
isomorphic. -/
theorem RelativeBundle.nonempty_isoClass_equiv_conjClasses_circle
    (Q : PrincipalBundleB Γ (BordismB.ClosedOrientedManifold.empty 0).carrier) :
    Nonempty (Quotient (isIsomorphicSetoid (RelativeBundle (BordismB.sphere 0).outEnd Q)) ≃
      ConjClasses Γ) := by
  obtain ⟨e₁, -⟩ := CostructuredArrow.exists_isoClass_equiv_ofCore
    (pullbackFunctor Γ (BordismB.sphere 0).outEnd) Q
  obtain ⟨e₂⟩ := BoundaryValue.nonempty_isoClass_equiv_conjClasses_circle (Γ := Γ) Q
  exact ⟨e₁.trans e₂⟩

/-- **The circle.**  The automorphism group of an object on the circle is the group of the
elements of `Γ` that commute with the holonomy of its bundle around the circle, at any point
`e` of the bundle: an automorphism corresponds to the element by which it moves `e`. -/
theorem RelativeBundle.exists_aut_mulEquiv_centralizer_circle
    {Q : PrincipalBundleB Γ (BordismB.ClosedOrientedManifold.empty 0).carrier}
    (a : RelativeBundle (BordismB.sphere 0).outEnd Q) {x : (BordismB.sphere 0).carrier}
    (e : a.left.of.proj ⁻¹' {x}) :
    ∃ ψ : Aut a ≃* Subgroup.centralizer (Set.range (a.left.of.holonomy e)),
      ∀ α : Aut a,
        MulOpposite.op (ψ α : Γ) • (e : a.left.of.TotalSpace) = α.hom.left.iso.hom.toFun e := by
  have key : ∀ (a : CostructuredArrow
      (pullbackFunctor Γ (BordismB.sphere 0).outEnd).core (Core.mk Q))
      (e : a.left.of.proj ⁻¹' {x}),
      ∃ ψ : Aut a ≃* Subgroup.centralizer (Set.range (a.left.of.holonomy e)),
        ∀ α : Aut a, MulOpposite.op (ψ α : Γ) • (e : a.left.of.TotalSpace) =
          α.hom.left.iso.hom.toFun e := fun a e => by
    obtain ⟨ψ, hψ⟩ := BoundaryValue.exists_aut_mulEquiv_centralizer_circle
      ((CostructuredArrow.ofCore (pullbackFunctor Γ (BordismB.sphere 0).outEnd) Q).obj a) e
    exact ⟨(CostructuredArrow.autMulEquivOfCore _ Q a).trans ψ, fun α => hψ _⟩
  exact key a e

/-- **Finiteness.**  For a finite group a bundle on a bordism with an identification of its
restriction to the outgoing end has finitely many automorphisms. -/
theorem RelativeBundle.finite_aut [Finite Γ] (a : RelativeBundle W.outEnd Q) : Finite (Aut a) :=
  have := BoundaryValue.finite_aut
    ((CostructuredArrow.ofCore (pullbackFunctor Γ W.outEnd) Q).obj a)
  CostructuredArrow.finite_aut_core (pullbackFunctor Γ W.outEnd) Q a

/-- **Finiteness.**  For a finite group the bundles on a bordism with an identification of
the restriction to the outgoing end form finitely many isomorphism classes: the bordism is a
compact manifold with boundary, so its bundles form finitely many classes, and over each
there are finitely many identifications.  The push-forward is a finite sum. -/
theorem RelativeBundle.finite_isoClass [Finite Γ] (Q : PrincipalBundleB Γ Y₁.carrier) :
    Finite (Quotient (isIsomorphicSetoid (RelativeBundle W.outEnd Q))) :=
  have := BoundaryValue.finite_isoClass (W := W) Q
  CostructuredArrow.finite_isoClass_core (pullbackFunctor Γ W.outEnd) Q

end Bordism

section BothOutgoing

variable {Γ : Type v} [Group Γ]

/-- **The interval with both end points outgoing.**  Read as a bordism from the empty manifold
to its two end points, the interval has its whole boundary as outgoing end.  For a group with
more than one element, every object `(P, θ)` has another one over the same bundle `Q` that is
not isomorphic to it: the object `(P, θ ∘ β)`, where `β` is the automorphism of the restriction
of `P` that is the restriction of an automorphism `φ ≠ 1` of `P` over the first end point and
the identity over the second one.  So there is more than one class over `Q`, although the
bundles on the interval are all isomorphic. -/
theorem RelativeBundle.exists_not_isIsomorphic_bendIn_interval [Nontrivial Γ]
    {Q : PrincipalBundleB Γ (BordismB.point.sum BordismB.point.reverse).carrier}
    (a : RelativeBundle BordismB.interval.bendIn.outEnd Q) :
    ∃ b : RelativeBundle BordismB.interval.bendIn.outEnd Q, ¬ IsIsomorphic a b := by
  obtain ⟨b', hb⟩ := BoundaryValue.exists_not_isIsomorphic_bendIn_interval
    ((CostructuredArrow.ofCore (pullbackFunctor Γ BordismB.interval.bendIn.outEnd) Q).obj a)
  obtain ⟨b, rfl⟩ := CostructuredArrow.exists_ofCore_obj_eq _ Q b'
  exact ⟨b, fun h => hb ((CostructuredArrow.isIsomorphic_ofCore_iff _ Q a b).2 h)⟩

/-- **The interval with both end points outgoing.**  For a group with more than one element
there are, over a bundle `Q` on the two end points, two objects that are not isomorphic: a
bundle on the interval with the identity of its restriction as identification, and the same
bundle with another identification. -/
theorem RelativeBundle.exists_pair_not_isIsomorphic_bendIn_interval [Nontrivial Γ] :
    ∃ (Q : PrincipalBundleB Γ (BordismB.point.sum BordismB.point.reverse).carrier)
      (a b : RelativeBundle BordismB.interval.bendIn.outEnd Q), ¬ IsIsomorphic a b := by
  obtain ⟨P⟩ := (inferInstance :
    Nonempty (PrincipalBundleB Γ BordismB.interval.bendIn.carrier))
  let a : RelativeBundle BordismB.interval.bendIn.outEnd
      (P.pullback BordismB.interval.bendIn.outEnd) :=
    CostructuredArrow.mkCore (pullbackFunctor Γ BordismB.interval.bendIn.outEnd) (P := P)
      (Iso.refl _)
  obtain ⟨b, hb⟩ := RelativeBundle.exists_not_isIsomorphic_bendIn_interval a
  exact ⟨_, a, b, hb⟩

end BothOutgoing

end FiniteGauge

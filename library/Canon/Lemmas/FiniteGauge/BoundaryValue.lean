/-
The bundles on a space with a morphism from the restriction along a map to a given bundle: the
comma category of the restriction functor, on the interval, the circle and bordisms.
-/
import Canon.Bordism.Bend
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.IntervalBordism
import Canon.Lemmas.Covering.Equivariant
import Canon.Lemmas.FiniteGauge.BoundaryFiniteness
import Canon.Lemmas.FiniteGauge.IsoClassCard
import Canon.Lemmas.FiniteGauge.RelativeBundle
import Canon.Lemmas.FiniteGauge.RelativeBundleAut
import Canon.Lemmas.FiniteGauge.SimplyConnected
import Canon.Lemmas.TopManifold.FlatModels

/-!
# The comma category of the restriction of bundles

For a continuous map `ι : Y → X` and a principal bundle `Q` over `Y`, the comma category of the
pull-back functor over `Q` has as objects the pairs of a bundle `P` on `X` and a morphism `θ`
from the pull-back of `P` to `Q`, and as morphisms the morphisms of bundles compatible with
these.  Morphisms of principal bundles are invertible, so this category is equivalent to the
groupoid in which `θ` and the morphisms are isomorphisms; the facts below are stated for the
comma category.

* The category is a groupoid; its automorphism groups are the kernels of the restriction of
  automorphisms, and an automorphism is trivial over the components that meet the image of `ι`.
* An isomorphism of the bundles over `Y` induces an equivalence of the categories.
* The pull-back along `ι` is an equivalence exactly when over every bundle on `Y` there is an
  object and exactly one morphism between any two objects.
* The empty space `Y`, the outgoing end of a bordism, the interval, the circle.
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
theorem BoundaryValue.isGroupoid : IsGroupoid (CostructuredArrow (pullbackFunctor Γ ι) Q) :=
  CostructuredArrow.isGroupoid_of_isGroupoid _ _

variable {ι Q}

/-- Automorphisms. The endomorphisms of `(P, θ)` are the endomorphisms of `P` whose restriction
along `ι` is the identity. -/
theorem BoundaryValue.exists_hom_left_eq_iff (a : CostructuredArrow (pullbackFunctor Γ ι) Q)
    (φ : a.left ⟶ a.left) :
    (∃ f : a ⟶ a, f.left = φ) ↔ φ.pullback ι = 𝟙 (a.left.pullback ι) := by
  have h : φ.pullback ι ≫ a.hom = a.hom ↔ φ.pullback ι = 𝟙 (a.left.pullback ι) :=
    ⟨fun h => (cancel_mono a.hom).1 (h.trans (Category.id_comp _).symm),
      fun h => by rw [h]; exact Category.id_comp _⟩
  rw [← h]
  exact ⟨fun ⟨f, hf⟩ => hf ▸ CostructuredArrow.w f,
    fun h => ⟨CostructuredArrow.homMk φ h, rfl⟩⟩

/-- A morphism is determined by its morphism of bundles on `X`. -/
theorem BoundaryValue.hom_ext_left {a b : CostructuredArrow (pullbackFunctor Γ ι) Q} (f g : a ⟶ b)
    (h : f.left = g.left) : f = g :=
  CostructuredArrow.hom_ext _ _ h

/-- **Automorphisms.**  The automorphism group of `(P, θ)` is the group of the automorphisms
of `P` that restrict to the identity along `ι`: the kernel of the restriction homomorphism from
the automorphisms of `P` to the automorphisms of the restriction of `P`. -/
theorem BoundaryValue.exists_aut_mulEquiv_ker (a : CostructuredArrow (pullbackFunctor Γ ι) Q) :
    ∃ e : Aut a ≃* ((pullbackFunctor Γ ι).mapAut a.left).ker,
      ∀ α : Aut a, (e α : Aut a.left).hom = α.hom.left := by
  have hg := BoundaryValue.isGroupoid ι Q
  have hmem : ∀ α : Aut a, (CostructuredArrow.proj (pullbackFunctor Γ ι) Q).mapAut a α ∈
      ((pullbackFunctor Γ ι).mapAut a.left).ker := fun α =>
    MonoidHom.mem_ker.2 (Iso.ext ((cancel_mono a.hom).1
      ((CostructuredArrow.w α.hom).trans (Category.id_comp _).symm)))
  have hw : ∀ β : ((pullbackFunctor Γ ι).mapAut a.left).ker,
      (pullbackFunctor Γ ι).map (β : Aut a.left).hom ≫ a.hom = a.hom := fun β => by
    have h0 : (pullbackFunctor Γ ι).mapAut a.left (β : Aut a.left) = 1 :=
      MonoidHom.mem_ker.1 β.2
    have h2 : (pullbackFunctor Γ ι).map (β : Aut a.left).hom = 𝟙 _ :=
      congrArg Iso.hom h0
    rw [h2]
    exact Category.id_comp _
  have hiso : ∀ f : a ⟶ a, IsIso f := fun f => hg.all_isIso f
  exact ⟨
    { toFun := fun α => ⟨_, hmem α⟩
      invFun := fun β =>
        @asIso _ _ _ _ (CostructuredArrow.homMk (β : Aut a.left).hom (hw β) : a ⟶ a) (hiso _)
      left_inv := fun α => Iso.ext (CostructuredArrow.hom_ext _ _ rfl)
      right_inv := fun β => Subtype.ext (Iso.ext rfl)
      map_mul' := fun α β => Subtype.ext (Iso.ext rfl) }, fun α => rfl⟩

/-- **Components that meet the boundary.**  An automorphism of `(P, θ)` is trivial over the
components of `X` that meet the image of `ι`: it fixes every point of `P` that lies over the
connected component of a point `ι y`. -/
theorem BoundaryValue.hom_left_apply_eq (a : CostructuredArrow (pullbackFunctor Γ ι) Q)
    (f : a ⟶ a) (y : Y)
    (p : a.left.TotalSpace) (hp : a.left.proj p ∈ connectedComponent (ι y)) :
    f.left.toFun p = p := by
  obtain ⟨e⟩ := a.left.nonempty_fiber (ι y)
  have h1 : f.left.pullback ι = 𝟙 (a.left.pullback ι) :=
    (BoundaryValue.exists_hom_left_eq_iff a f.left).1 ⟨f, rfl⟩
  have h2 := congrArg (fun χ : a.left.pullback ι ⟶ a.left.pullback ι =>
    (χ.toFun (⟨(y, (e : a.left.TotalSpace)), e.2.symm⟩ :
      {q : Y × a.left.TotalSpace // ι q.1 = a.left.proj q.2})).1.2) h1
  have h3 : f.left.toFun e = (𝟙 a.left : a.left ⟶ a.left).toFun e := h2
  have hp' : a.left.proj p ∈ connectedComponent (a.left.proj (e : a.left.TotalSpace)) := by
    rw [show a.left.proj (e : a.left.TotalSpace) = ι y from e.2]
    exact hp
  exact hom_apply_eq_of_mem_connectedComponent f.left (𝟙 a.left) h3 hp'

/-- **When the restriction is an equivalence.**  The pull-back along `ι` is an equivalence from
the groupoid of the bundles on `X` to the groupoid of the bundles on `Y` if and only if over
every bundle `Q` on `Y` there is a bundle on `X` with an identification of its restriction with
`Q`, and exactly one morphism between any two of them. -/
theorem BoundaryValue.isEquivalence_pullbackFunctor_iff :
    (pullbackFunctor Γ ι).IsEquivalence ↔
      ∀ Q : PrincipalBundleB Γ Y, Nonempty (CostructuredArrow (pullbackFunctor Γ ι) Q) ∧
        ∀ a b : CostructuredArrow (pullbackFunctor Γ ι) Q, Nonempty (Unique (a ⟶ b)) := by
  constructor
  · intro hF Q
    refine ⟨⟨CostructuredArrow.mk (S := pullbackFunctor Γ ι)
      ((pullbackFunctor Γ ι).objObjPreimageIso Q).hom⟩, fun a b => ?_⟩
    exact CostructuredArrow.nonempty_unique_hom (pullbackFunctor Γ ι) a b
  · intro h
    refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
    · intro P P' φ ψ hφψ
      let a : CostructuredArrow (pullbackFunctor Γ ι) ((pullbackFunctor Γ ι).obj P') :=
        CostructuredArrow.mk ((pullbackFunctor Γ ι).map φ)
      let b : CostructuredArrow (pullbackFunctor Γ ι) ((pullbackFunctor Γ ι).obj P') :=
        CostructuredArrow.mk (𝟙 ((pullbackFunctor Γ ι).obj P'))
      obtain ⟨u⟩ := (h _).2 a b
      have h1 : (CostructuredArrow.homMk φ (Category.comp_id _) : a ⟶ b) =
          CostructuredArrow.homMk ψ ((Category.comp_id _).trans hφψ.symm) :=
        u.instSubsingleton.elim _ _
      exact congrArg CommaMorphism.left h1
    · intro P P' g
      let a : CostructuredArrow (pullbackFunctor Γ ι) ((pullbackFunctor Γ ι).obj P') :=
        CostructuredArrow.mk g
      let b : CostructuredArrow (pullbackFunctor Γ ι) ((pullbackFunctor Γ ι).obj P') :=
        CostructuredArrow.mk (𝟙 ((pullbackFunctor Γ ι).obj P'))
      obtain ⟨u⟩ := (h _).2 a b
      exact ⟨u.default.left, (Category.comp_id _).symm.trans (CostructuredArrow.w u.default)⟩
    · intro Q
      obtain ⟨a⟩ := (h Q).1
      have : IsIso a.hom := IsGroupoid.all_isIso _
      exact ⟨a.left, ⟨asIso a.hom⟩⟩

/-- **The identity map.**  When the boundary is the whole space, a bundle with boundary value
`Q` is `Q`: there is an object over every `Q`, and exactly one morphism between any two. -/
theorem BoundaryValue.nonempty_unique_hom_id (Q : PrincipalBundleB Γ X) :
    Nonempty (CostructuredArrow (pullbackFunctor Γ (ContinuousMap.id X)) Q) ∧
      ∀ a b : CostructuredArrow (pullbackFunctor Γ (ContinuousMap.id X)) Q,
        Nonempty (Unique (a ⟶ b)) :=
  ⟨⟨CostructuredArrow.mk (S := pullbackFunctor Γ (ContinuousMap.id X)) (pullbackIdHom Q)⟩,
    fun a b => CostructuredArrow.nonempty_unique_hom (pullbackFunctor Γ (ContinuousMap.id X)) a b⟩

/-- **Empty boundary.**  When `Y` is empty nothing is fixed: every bundle on `X` occurs. -/
theorem BoundaryValue.exists_left_eq_of_isEmpty [IsEmpty Y] (Q : PrincipalBundleB Γ Y)
    (P : PrincipalBundleB Γ X) : ∃ a : CostructuredArrow (pullbackFunctor Γ ι) Q, a.left = P :=
  exists_costructuredArrow_left_eq_of_isEmpty ι Q P

/-- **Empty boundary.**  The morphisms are all the morphisms of bundles on `X`. -/
theorem BoundaryValue.exists_hom_left_eq_of_isEmpty [IsEmpty Y]
    (a b : CostructuredArrow (pullbackFunctor Γ ι) Q)
    (φ : a.left ⟶ b.left) : ∃ f : a ⟶ b, f.left = φ := by
  obtain ⟨hu⟩ := nonempty_unique_hom_of_isEmpty (a.left.pullback ι) Q
  exact ⟨CostructuredArrow.homMk φ (hu.instSubsingleton.elim _ _), rfl⟩

/-- **Empty boundary.**  The automorphism group of a bundle with the empty identification is
the automorphism group of the bundle. -/
theorem BoundaryValue.exists_aut_mulEquiv_of_isEmpty [IsEmpty Y]
    (a : CostructuredArrow (pullbackFunctor Γ ι) Q) :
    ∃ e : Aut a ≃* Aut a.left, ∀ α : Aut a, (e α).hom = α.hom.left := by
  have hg := BoundaryValue.isGroupoid ι Q
  have hiso : ∀ f : a ⟶ a, IsIso f := fun f => hg.all_isIso f
  refine ⟨MulEquiv.ofBijective
    ((CostructuredArrow.proj (pullbackFunctor Γ ι) Q).mapAut a) ⟨fun α β h => ?_,
      fun β => ?_⟩, fun α => rfl⟩
  · exact Iso.ext (BoundaryValue.hom_ext_left _ _ (congrArg Iso.hom h))
  · obtain ⟨f, hf⟩ := BoundaryValue.exists_hom_left_eq_of_isEmpty a a β.hom
    exact ⟨@asIso _ _ _ _ f (hiso f), Iso.ext hf⟩

/-- **Empty boundary.**  The isomorphism classes are those of the bundles on `X`: sending
`(P, θ)` to `P` is a bijection between the classes. -/
theorem BoundaryValue.exists_isoClass_equiv_of_isEmpty [IsEmpty Y] :
    ∃ e : Quotient (isIsomorphicSetoid (CostructuredArrow (pullbackFunctor Γ ι) Q)) ≃
        Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)),
      ∀ a : CostructuredArrow (pullbackFunctor Γ ι) Q,
        e (Quotient.mk _ a) = Quotient.mk _ a.left := by
  have := BoundaryValue.isGroupoid ι Q
  refine exists_isoClass_equiv_of_homEquiv
    (fun a : CostructuredArrow (pullbackFunctor Γ ι) Q => a.left)
    (fun a b => nonempty_hom_equiv_left_of_isEmpty ι a b) fun P => ?_
  obtain ⟨a, rfl⟩ := BoundaryValue.exists_left_eq_of_isEmpty (ι := ι) Q P
  exact ⟨a, ⟨𝟙 _⟩⟩

end General

section Bordism

variable {Γ : Type v} [Group Γ] {m : ℕ} {Y₀ Y₁ : BordismB.ClosedOrientedManifold m}
  {W : BordismB Y₀ Y₁} {Q : PrincipalBundleB Γ Y₁.carrier}

/-- **Empty outgoing end, connected bordism.**  The automorphism group of an object is the
group of the elements of `Γ` that commute with the holonomy of its bundle, at any point `e` of
the bundle: an automorphism corresponds to the element by which it moves `e`. -/
theorem BoundaryValue.exists_aut_mulEquiv_centralizer_of_isEmpty [IsEmpty Y₁.carrier]
    [PathConnectedSpace W.carrier] (a : CostructuredArrow (pullbackFunctor Γ W.outEnd) Q)
    {x : W.carrier}
    (e : a.left.proj ⁻¹' {x}) :
    ∃ ψ : Aut a ≃* Subgroup.centralizer (Set.range (a.left.holonomy e)),
      ∀ α : Aut a, MulOpposite.op (ψ α : Γ) • (e : a.left.TotalSpace) = α.hom.left.toFun e := by
  have : LocallyPathConnectedSpace W.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace (m + 1)) _
  obtain ⟨ε, hε⟩ := BoundaryValue.exists_aut_mulEquiv_of_isEmpty a
  refine ⟨ε.trans (a.left.autEquivCentralizer e), fun α => ?_⟩
  rw [← hε α]
  exact a.left.op_autEquivCentralizer_smul e (ε α)

variable (W) in
/-- **Empty incoming end.**  When the incoming end of the bordism is empty, the outgoing end is
the whole boundary of the bordism: the bundles are then relative to the whole boundary. -/
theorem BoundaryValue.range_outEnd_eq_boundary_of_isEmpty [IsEmpty Y₀.carrier] :
    Set.range W.outEnd = (𝓡∂ (m + 1)).boundary W.carrier := by
  rw [W.boundary_eq, Set.image_eq_empty.2 (Set.eq_empty_of_isEmpty _), Set.empty_union]
  exact W.image_outCollar_zero.symm

/-- **Empty incoming end.**  When the incoming end is empty, the automorphisms of `(P, θ)` are
the automorphisms of `P` that fix every point of `P` over the boundary of the bordism. -/
theorem BoundaryValue.exists_hom_left_eq_iff_of_isEmpty [IsEmpty Y₀.carrier]
    (a : CostructuredArrow (pullbackFunctor Γ W.outEnd) Q) (φ : a.left ⟶ a.left) :
    (∃ f : a ⟶ a, f.left = φ) ↔
      ∀ p : a.left.TotalSpace, a.left.proj p ∈ (𝓡∂ (m + 1)).boundary W.carrier →
        φ.toFun p = p := by
  rw [BoundaryValue.exists_hom_left_eq_iff,
    ← BoundaryValue.range_outEnd_eq_boundary_of_isEmpty W]
  constructor
  · rintro h p ⟨y, hy⟩
    exact congrArg (fun χ : a.left.pullback W.outEnd ⟶ a.left.pullback W.outEnd =>
      (χ.toFun (⟨(y, p), hy⟩ :
        {q : Y₁.carrier × a.left.TotalSpace // W.outEnd q.1 = a.left.proj q.2})).1.2) h
  · intro h
    refine PrincipalBundleB.Hom.ext (funext fun q => Subtype.ext (Prod.ext rfl ?_))
    exact h _ ⟨_, q.2⟩

/-- **The interval.**  On the interval, a bordism from the point to itself, there is a bundle
with an identification of its restriction to the end point `1` with any bundle `Q` over the
point. -/
theorem BoundaryValue.nonempty_interval (Q : PrincipalBundleB Γ BordismB.point.carrier) :
    Nonempty (CostructuredArrow (pullbackFunctor Γ BordismB.interval.outEnd) Q) := by
  have : SimplyConnectedSpace BordismB.point.carrier :=
    inferInstanceAs (SimplyConnectedSpace (EuclideanSpace ℝ (Fin 0)))
  have : LocallyPathConnectedSpace BordismB.point.carrier :=
    inferInstanceAs (LocallyPathConnectedSpace (EuclideanSpace ℝ (Fin 0)))
  obtain ⟨P⟩ := (inferInstance : Nonempty (PrincipalBundleB Γ BordismB.interval.carrier))
  obtain ⟨θ⟩ := isIsomorphic_of_simplyConnectedSpace (P.pullback BordismB.interval.outEnd) Q
  exact ⟨CostructuredArrow.mk (S := pullbackFunctor Γ BordismB.interval.outEnd) θ.hom⟩

/-- **The interval.**  On the interval, a connected bordism that meets its outgoing end, any
two bundles with an identification of the restriction to the end point `1` are isomorphic, by
exactly one morphism: there is one isomorphism class, and it has no automorphism other than
the identity, although the automorphism group of the bundle on the interval is the group `Γ`. -/
theorem BoundaryValue.nonempty_unique_hom_interval
    {Q : PrincipalBundleB Γ BordismB.point.carrier}
    (a b : CostructuredArrow (pullbackFunctor Γ BordismB.interval.outEnd) Q) :
    Nonempty (Unique (a ⟶ b)) := by
  have : SimplyConnectedSpace BordismB.interval.carrier :=
    have : ContractibleSpace (Set.Icc (0 : ℝ) 1) :=
      (convex_Icc 0 1).contractibleSpace (Set.nonempty_Icc.2 zero_le_one)
    inferInstanceAs (SimplyConnectedSpace (Set.Icc (0 : ℝ) 1))
  have : LocallyPathConnectedSpace BordismB.interval.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace (0 + 1)) _
  have : PathConnectedSpace BordismB.point.carrier :=
    inferInstanceAs (PathConnectedSpace (EuclideanSpace ℝ (Fin 0)))
  have := full_pullbackFunctor_of_simplyConnectedSpace (Γ := Γ) BordismB.interval.outEnd
  have := faithful_pullbackFunctor (Γ := Γ) BordismB.interval.outEnd
  exact CostructuredArrow.nonempty_unique_hom (pullbackFunctor Γ BordismB.interval.outEnd) a b

/-- On the interval the automorphism group of the bundle alone is the group `Γ`: fixing the
restriction to the outgoing end is what removes the automorphisms. -/
theorem BoundaryValue.nonempty_aut_left_mulEquiv_interval
    {Q : PrincipalBundleB Γ BordismB.point.carrier}
    (a : CostructuredArrow (pullbackFunctor Γ BordismB.interval.outEnd) Q) :
    Nonempty (Aut a.left ≃* Γ) := by
  have : SimplyConnectedSpace BordismB.interval.carrier :=
    have : ContractibleSpace (Set.Icc (0 : ℝ) 1) :=
      (convex_Icc 0 1).contractibleSpace (Set.nonempty_Icc.2 zero_le_one)
    inferInstanceAs (SimplyConnectedSpace (Set.Icc (0 : ℝ) 1))
  have : LocallyPathConnectedSpace BordismB.interval.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace (0 + 1)) _
  exact nonempty_aut_mulEquiv_of_simplyConnectedSpace a.left

/-- **The interval: an automorphism of the bundle that is not one of the pair.**  For a group
with more than one element, the bundle `P` of an object `(P, θ)` on the interval has an
automorphism that does not come from a morphism of `(P, θ)`: it does not restrict to the
identity over the end point `1`. -/
theorem BoundaryValue.exists_hom_left_ne_interval [Nontrivial Γ]
    {Q : PrincipalBundleB Γ BordismB.point.carrier}
    (a : CostructuredArrow (pullbackFunctor Γ BordismB.interval.outEnd) Q) :
    ∃ φ : a.left ⟶ a.left, ¬ ∃ f : a ⟶ a, f.left = φ := by
  obtain ⟨ψ⟩ := BoundaryValue.nonempty_aut_left_mulEquiv_interval a
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  obtain ⟨α, hα⟩ : ∃ α : Aut a.left, α ≠ 1 :=
    ⟨ψ.symm g, fun h => hg (by simpa using congrArg ψ h)⟩
  refine ⟨α.hom, ?_⟩
  rintro ⟨f, hf⟩
  obtain ⟨u⟩ := BoundaryValue.nonempty_unique_hom_interval a a
  have h1 : f = 𝟙 a := u.instSubsingleton.elim _ _
  rw [h1] at hf
  exact hα (Iso.ext hf.symm)

/-- **The interval with both end points incoming.**  Read as a bordism from its two end points
to the empty manifold, the interval has an empty outgoing end, so nothing is held fixed: there
is an object, any two objects are isomorphic, and the automorphism group of every object is
the group `Γ`, a non-trivial automorphism group when the group is not trivial.  The incoming
end is not held fixed. -/
theorem BoundaryValue.aut_mulEquiv_bendOut_interval
    (Q : PrincipalBundleB Γ (BordismB.ClosedOrientedManifold.empty 0).carrier) :
    Nonempty (CostructuredArrow (pullbackFunctor Γ BordismB.interval.bendOut.outEnd) Q) ∧
      (∀ a b : CostructuredArrow (pullbackFunctor Γ BordismB.interval.bendOut.outEnd) Q,
        IsIsomorphic a b) ∧
      ∀ a : CostructuredArrow (pullbackFunctor Γ BordismB.interval.bendOut.outEnd) Q,
        Nonempty (Aut a ≃* Γ) := by
  have : SimplyConnectedSpace BordismB.interval.bendOut.carrier :=
    have : ContractibleSpace (Set.Icc (0 : ℝ) 1) :=
      (convex_Icc 0 1).contractibleSpace (Set.nonempty_Icc.2 zero_le_one)
    inferInstanceAs (SimplyConnectedSpace (Set.Icc (0 : ℝ) 1))
  have : LocallyPathConnectedSpace BordismB.interval.bendOut.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace (0 + 1)) _
  have := BoundaryValue.isGroupoid BordismB.interval.bendOut.outEnd Q
  obtain ⟨P⟩ := (inferInstance :
    Nonempty (PrincipalBundleB Γ BordismB.interval.bendOut.carrier))
  refine ⟨?_, fun a b => ?_, fun a => ?_⟩
  · obtain ⟨a, -⟩ := BoundaryValue.exists_left_eq_of_isEmpty Q P
    exact ⟨a⟩
  · obtain ⟨e⟩ := isIsomorphic_of_simplyConnectedSpace a.left b.left
    obtain ⟨f, -⟩ := BoundaryValue.exists_hom_left_eq_of_isEmpty a b e.hom
    exact ⟨asIso f⟩
  · obtain ⟨ε, -⟩ := BoundaryValue.exists_aut_mulEquiv_of_isEmpty a
    obtain ⟨ψ⟩ := nonempty_aut_mulEquiv_of_simplyConnectedSpace a.left
    exact ⟨ε.trans ψ⟩

/-- **The circle.**  On the circle, a closed bordism between empty manifolds, the isomorphism
classes correspond to the conjugacy classes of the group: the holonomy around the circle, up
to conjugation.  For a group with more than one element there are objects that are not
isomorphic. -/
theorem BoundaryValue.nonempty_isoClass_equiv_conjClasses_circle
    (Q : PrincipalBundleB Γ (BordismB.ClosedOrientedManifold.empty 0).carrier) :
    Nonempty (Quotient (isIsomorphicSetoid
      (CostructuredArrow (pullbackFunctor Γ (BordismB.sphere 0).outEnd) Q)) ≃
      ConjClasses Γ) := by
  let φ : Circle ≃ₜ (BordismB.sphere 0).carrier := Circle.homeomorphEuclideanSphere
  obtain ⟨e₁, -⟩ := BoundaryValue.exists_isoClass_equiv_of_isEmpty
    (ι := (BordismB.sphere 0).outEnd) (Q := Q)
  obtain ⟨e₂⟩ := nonempty_isoClass_equiv_of_homeomorph (Γ := Γ) φ
  obtain ⟨e₃⟩ := nonempty_isoClass_circle_equiv Γ
  exact ⟨e₁.trans (e₂.symm.trans e₃)⟩

/-- **The circle.**  The automorphism group of an object on the circle is the group of the
elements of `Γ` that commute with the holonomy of its bundle around the circle, at any point
`e` of the bundle: an automorphism corresponds to the element by which it moves `e`. -/
theorem BoundaryValue.exists_aut_mulEquiv_centralizer_circle
    {Q : PrincipalBundleB Γ (BordismB.ClosedOrientedManifold.empty 0).carrier}
    (a : CostructuredArrow (pullbackFunctor Γ (BordismB.sphere 0).outEnd) Q)
    {x : (BordismB.sphere 0).carrier}
    (e : a.left.proj ⁻¹' {x}) :
    ∃ ψ : Aut a ≃* Subgroup.centralizer (Set.range (a.left.holonomy e)),
      ∀ α : Aut a, MulOpposite.op (ψ α : Γ) • (e : a.left.TotalSpace) = α.hom.left.toFun e := by
  let φ : Circle ≃ₜ (BordismB.sphere 0).carrier := Circle.homeomorphEuclideanSphere
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have : PathConnectedSpace Circle := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have : PathConnectedSpace (BordismB.sphere 0).carrier :=
    φ.surjective.pathConnectedSpace φ.continuous
  exact BoundaryValue.exists_aut_mulEquiv_centralizer_of_isEmpty a e

/-- **Finiteness.**  For a finite group a bundle on a bordism with an identification of its
restriction to the outgoing end has finitely many automorphisms. -/
theorem BoundaryValue.finite_aut [Finite Γ] (a : CostructuredArrow (pullbackFunctor Γ W.outEnd) Q) :
    Finite (Aut a) :=
  have : Finite (ConnectedComponents W.carrier) :=
    ChartedSpace.finite_connectedComponents (EuclideanHalfSpace (m + 1)) W.carrier
  finite_aut_costructuredArrow W.outEnd a

/-- **Finiteness.**  For a finite group the bundles on a bordism with an identification of
the restriction to the outgoing end form finitely many isomorphism classes: the bordism is a
compact manifold with boundary, so its bundles form finitely many classes, and over each
there are finitely many identifications.  The push-forward is a finite sum. -/
theorem BoundaryValue.finite_isoClass [Finite Γ] (Q : PrincipalBundleB Γ Y₁.carrier) :
    Finite (Quotient (isIsomorphicSetoid (CostructuredArrow (pullbackFunctor Γ W.outEnd) Q))) :=
  have : Finite (ConnectedComponents Y₁.carrier) :=
    ChartedSpace.finite_connectedComponents (EuclideanSpace ℝ (Fin m)) Y₁.carrier
  have : Finite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ W.carrier))) :=
    finite_isoClass_of_compactSpace_halfSpace Γ (m + 1) W.carrier
  finite_isoClass_costructuredArrow W.outEnd Q

end Bordism

section BothOutgoing

variable {Γ : Type v} [Group Γ]

/-- **The interval with both end points outgoing.**  Read as a bordism from the empty manifold
to its two end points, the interval has its whole boundary as outgoing end.  For a group with
more than one element, every object `(P, θ)` has another one over the same bundle `Q` that is
not isomorphic to it: the object `(P, θ ∘ β)`, where `β` is the automorphism of the restriction
of `P` that is the restriction of an automorphism `φ ≠ 1` of `P` over the first end point and
the identity over the second one.  An isomorphism would be an automorphism of `P` that is the
identity over the second end point, so the identity, as the interval is connected, and then
`φ` would be the identity over the first end point, so the identity.  So there is more than
one class over `Q`, although the bundles on the interval are all isomorphic. -/
theorem BoundaryValue.exists_not_isIsomorphic_bendIn_interval [Nontrivial Γ]
    {Q : PrincipalBundleB Γ (BordismB.point.sum BordismB.point.reverse).carrier}
    (a : CostructuredArrow (pullbackFunctor Γ BordismB.interval.bendIn.outEnd) Q) :
    ∃ b : CostructuredArrow (pullbackFunctor Γ BordismB.interval.bendIn.outEnd) Q,
      ¬ IsIsomorphic a b := by
  classical
  have : SimplyConnectedSpace BordismB.interval.bendIn.carrier :=
    have : ContractibleSpace (Set.Icc (0 : ℝ) 1) :=
      (convex_Icc 0 1).contractibleSpace (Set.nonempty_Icc.2 zero_le_one)
    inferInstanceAs (SimplyConnectedSpace (Set.Icc (0 : ℝ) 1))
  have : LocallyPathConnectedSpace BordismB.interval.bendIn.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace (0 + 1)) _
  have hconn : ∀ x : BordismB.interval.bendIn.carrier, connectedComponent x = Set.univ :=
    fun x => PreconnectedSpace.connectedComponent_eq_univ x
  -- an automorphism of the bundle on the interval other than the identity
  obtain ⟨ψ⟩ := nonempty_aut_mulEquiv_of_simplyConnectedSpace a.left
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  obtain ⟨φ, hφ⟩ : ∃ φ : Aut a.left, φ ≠ 1 :=
    ⟨ψ.symm g, fun h => hg (by simpa using congrArg ψ h)⟩
  let ι := BordismB.interval.bendIn.outEnd
  -- the two end points: the first lies in the clopen set `A`, the second does not
  let A : Set (BordismB.point.sum BordismB.point.reverse).carrier :=
    Set.range (Sum.inl : BordismB.point.carrier →
      BordismB.point.carrier ⊕ BordismB.point.reverse.carrier)
  have hA : IsClopen A := ⟨isClosed_range_inl, isOpen_range_inl⟩
  let y₀ : (BordismB.point.sum BordismB.point.reverse).carrier :=
    (Sum.inl (0 : EuclideanSpace ℝ (Fin 0)) :
      BordismB.point.carrier ⊕ BordismB.point.reverse.carrier)
  let y₁ : (BordismB.point.sum BordismB.point.reverse).carrier :=
    (Sum.inr (0 : EuclideanSpace ℝ (Fin 0)) :
      BordismB.point.carrier ⊕ BordismB.point.reverse.carrier)
  have hy₀ : y₀ ∈ A := ⟨_, rfl⟩
  have hy₁ : y₁ ∉ A := fun ⟨_, hz⟩ => Sum.inl_ne_inr hz
  -- the automorphism of the restriction of the bundle that is `φ` over the first end point
  let R : PrincipalBundleB Γ (BordismB.point.sum BordismB.point.reverse).carrier :=
    a.left.pullback ι
  let s : Set R.TotalSpace := R.proj ⁻¹' A
  have hs : IsClopen s := hA.preimage R.isQuotientCoveringMap.isCoveringMap.continuous
  have hsmul : ∀ (γ : Γᵐᵒᵖ) (q : R.TotalSpace), γ • q ∈ s ↔ q ∈ s := fun γ q => by
    have h : R.proj (γ • q) = R.proj q := R.isQuotientCoveringMap.map_smul γ
    change R.proj (γ • q) ∈ A ↔ R.proj q ∈ A
    rw [h]
  let β : R ⟶ R :=
    { toFun := fun q => if q ∈ s then (φ.hom.pullback ι).toFun q else q
      continuous_toFun := by
        refine Continuous.if (fun q hq => ?_) (φ.hom.pullback ι).continuous_toFun continuous_id
        have hq' : q ∈ frontier s := hq
        rw [hs.frontier_eq] at hq'
        exact hq'.elim
      map_smul' := fun γ q => by
        by_cases hq : q ∈ s
        · rw [if_pos ((hsmul γ q).2 hq), if_pos hq]
          exact (φ.hom.pullback ι).map_smul' γ q
        · rw [if_neg (fun h => hq ((hsmul γ q).1 h)), if_neg hq]
      proj_toFun := fun q => by
        by_cases hq : q ∈ s
        · rw [if_pos hq]
          exact (φ.hom.pullback ι).proj_toFun q
        · rw [if_neg hq] }
  refine ⟨CostructuredArrow.mk (S := pullbackFunctor Γ ι) (Y := a.left) (β ≫ a.hom), ?_⟩
  rintro ⟨e⟩
  let f : a.left ⟶ a.left := e.hom.left
  have hw : f.pullback ι ≫ β = 𝟙 R :=
    (cancel_mono a.hom).1 ((Category.assoc _ _ _).trans
      ((CostructuredArrow.w e.hom).trans (Category.id_comp _).symm))
  -- a point of the bundle over each end point
  obtain ⟨e₁⟩ := a.left.nonempty_fiber (ι y₁)
  obtain ⟨e₀⟩ := a.left.nonempty_fiber (ι y₀)
  let x₁ : R.TotalSpace := ⟨(y₁, (e₁ : a.left.TotalSpace)), e₁.2.symm⟩
  let x₀ : R.TotalSpace := ⟨(y₀, (e₀ : a.left.TotalSpace)), e₀.2.symm⟩
  -- over the second end point `β` is the identity, so the isomorphism fixes the point there
  have h1 : f.toFun (e₁ : a.left.TotalSpace) = (e₁ : a.left.TotalSpace) := by
    have hβ : β.toFun ((f.pullback ι).toFun x₁) = x₁ :=
      congrArg (fun χ : R ⟶ R => χ.toFun x₁) hw
    have hns : (f.pullback ι).toFun x₁ ∉ s := hy₁
    exact congrArg (fun x : R.TotalSpace => x.1.2) ((if_neg hns).symm.trans hβ)
  -- the interval is connected, so the isomorphism is the identity
  have h2 : f.toFun (e₀ : a.left.TotalSpace) = (e₀ : a.left.TotalSpace) :=
    hom_apply_eq_of_mem_connectedComponent f (𝟙 a.left) h1
      (by rw [hconn]; exact Set.mem_univ _)
  -- over the first end point `β` is `φ`, so `φ` fixes the point there
  have hβ : β.toFun ((f.pullback ι).toFun x₀) = x₀ :=
    congrArg (fun χ : R ⟶ R => χ.toFun x₀) hw
  have hx₀ : (f.pullback ι).toFun x₀ = x₀ := Subtype.ext (Prod.ext rfl h2)
  rw [hx₀] at hβ
  have hs₀ : x₀ ∈ s := hy₀
  have h3 : φ.hom.toFun (e₀ : a.left.TotalSpace) = (e₀ : a.left.TotalSpace) :=
    congrArg (fun x : R.TotalSpace => x.1.2) ((if_pos hs₀).symm.trans hβ)
  -- so `φ` is the identity
  refine hφ (Iso.ext (PrincipalBundleB.Hom.ext (funext fun p => ?_)))
  exact hom_apply_eq_of_mem_connectedComponent φ.hom (𝟙 a.left) h3
    (by rw [hconn]; exact Set.mem_univ _)

end BothOutgoing

end FiniteGauge

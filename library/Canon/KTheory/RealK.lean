import Canon.AlgebraicTopology.KTheory.Reduced
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Atiyah's Real K-theory

Spaces with involution, Real vector bundles, the group `KR` of Real bundles, its relative form by
collapsing a subspace and its negative degrees by products with balls, together with the relative
groups of complex K-theory in the same form.
-/

noncomputable section

open Bundle

namespace KTheory

/-- A Real space: a topological space with a continuous involution.

See more: standard textbooks
Convention: compactness and the Hausdorff property are hypotheses of the statements that need them; no identification of KR of a non-compact space with compactly supported or representable theory is made.
-/
structure RealSpace where
  /-- The space. -/
  carrier : Type
  /-- Its topology. -/
  [topology : TopologicalSpace carrier]
  /-- The involution. -/
  conj : C(carrier, carrier)
  /-- Applying the involution twice gives the identity. -/
  conj_conj : ∀ x, conj (conj x) = x

instance (X : RealSpace) : TopologicalSpace X.carrier := X.topology

namespace RealSpace

/-- A space with the trivial involution.

See more: standard textbooks
-/
def trivial (X : Type) [TopologicalSpace X] : RealSpace where
  carrier := X
  conj := ContinuousMap.id X
  conj_conj _ := rfl

/-- The product of two Real spaces, with the product involution.

See more: standard textbooks
-/
def prod (X Y : RealSpace) : RealSpace where
  carrier := X.carrier × Y.carrier
  conj := X.conj.prodMap Y.conj
  conj_conj p := Prod.ext (X.conj_conj p.1) (Y.conj_conj p.2)

/-- The linear involution of `ℝ^p × ℝ^r` that reverses the first `p` coordinates. -/
def reverse (p r : ℕ) (v : EuclideanSpace ℝ (Fin p ⊕ Fin r)) :
    EuclideanSpace ℝ (Fin p ⊕ Fin r) :=
  WithLp.toLp 2 (Sum.elim (fun j => -v (.inl j)) fun j => v (.inr j))

/-- Reversing coordinates preserves the norm. -/
theorem norm_reverse (p r : ℕ) (v : EuclideanSpace ℝ (Fin p ⊕ Fin r)) :
    ‖reverse p r v‖ = ‖v‖ := by
  simp [reverse, EuclideanSpace.norm_eq, Fintype.sum_sum_type]

/-- The closed unit ball `B^{p,r}` of `ℝ^p × ℝ^r`, with the involution that changes the sign of
the first `p` coordinates and fixes the last `r`.

See more: standard textbooks
Convention: Atiyah's notation, the first index counting the reversed coordinates.
-/
def ball (p r : ℕ) : RealSpace where
  carrier := Metric.closedBall (0 : EuclideanSpace ℝ (Fin p ⊕ Fin r)) 1
  conj :=
    { toFun := fun v => ⟨reverse p r v.1, by
        have hv := v.2
        rw [mem_closedBall_zero_iff] at hv ⊢
        rwa [norm_reverse]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        rcases i with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop }
  conj_conj v := by
    apply Subtype.ext
    ext i
    rcases i with j | j <;> simp [reverse]

/-- The boundary sphere `S^{p,r}` in the ball `B^{p,r}`; it is empty for `p + r = 0`.

See more: standard textbooks
-/
def sphere (p r : ℕ) : Set (ball p r).carrier :=
  {v | ‖(v.1 : EuclideanSpace ℝ (Fin p ⊕ Fin r))‖ = 1}

/-- A point, with its only involution.

See more: standard textbooks
-/
def point : RealSpace := trivial PUnit

end RealSpace

/-- The relation that identifies the points of `Y` with each other and with an added point. -/
def collapseRel (X : Type) (Y : Set X) (a b : X ⊕ PUnit.{1}) : Prop :=
  Sum.elim (fun x => x ∈ Y) (fun _ => True) a ∧ Sum.elim (fun x => x ∈ Y) (fun _ => True) b

/-- The pointed space `X/Y`: a point is added and `Y` is identified with it, so that `X/∅` is `X`
with a disjoint basepoint.

See more: standard textbooks
-/
def Collapse (X : Type) [TopologicalSpace X] (Y : Set X) : Type :=
  Quot (collapseRel X Y)

instance (X : Type) [TopologicalSpace X] (Y : Set X) : TopologicalSpace (Collapse X Y) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The inclusion of the basepoint of `X/Y`. -/
def collapseBase (X : Type) [TopologicalSpace X] (Y : Set X) : C(PUnit.{1}, Collapse X Y) :=
  ContinuousMap.const _ (Quot.mk _ (Sum.inr PUnit.unit))

namespace RealSpace

variable (X : RealSpace) (Y : Set X.carrier)

/-- The pointed Real space `X/Y` of an invariant subspace, with the induced involution.

See more: standard textbooks
-/
def collapse (hY : Set.MapsTo X.conj Y Y) : RealSpace where
  carrier := Collapse X.carrier Y
  conj :=
    { toFun := Quot.map (Sum.map X.conj id) fun a b h => by
        obtain ⟨ha, hb⟩ := h
        constructor
        · rcases a with x | u
          · exact hY ha
          · exact True.intro
        · rcases b with x | u
          · exact hY hb
          · exact True.intro
      continuous_toFun := continuous_quot_lift _
        (continuous_quot_mk.comp (X.conj.continuous.sumMap continuous_id)) }
  conj_conj := Quot.ind fun a => by
    rcases a with x | u
    · exact congrArg (fun y => Quot.mk _ (Sum.inl y)) (X.conj_conj x)
    · rfl

end RealSpace

/-- A Real vector bundle: a complex vector bundle with a continuous involution of the total space
that covers the involution of the base and is conjugate-linear on each fibre. Its component from
the fibre over `x` is indexed by the equality `y = conj x` that names the target fibre.

See more: standard textbooks
-/
structure RealBundle (X : RealSpace) where
  /-- The underlying complex vector bundle. -/
  bundle : ComplexVectorBundle X.carrier
  /-- The conjugate-linear map from the fibre over `x` to the fibre over its image. -/
  conjMap : ∀ {x y : X.carrier}, y = X.conj x →
    (bundle.E x →ₛₗ[starRingEnd ℂ] bundle.E y)
  /-- The map is an involution. -/
  conjMap_conjMap : ∀ {x y : X.carrier} (h : y = X.conj x) (h' : x = X.conj y)
    (v : bundle.E x), conjMap h' (conjMap h v) = v
  /-- The map of total spaces is continuous. -/
  continuous_conjMap : Continuous fun p : TotalSpace ℂ bundle.E =>
    (⟨X.conj p.proj, conjMap rfl p.snd⟩ : TotalSpace ℂ bundle.E)

namespace RealBundle

variable {X W : RealSpace}

/-- An isomorphism of Real bundles: a continuous fibrewise complex-linear isomorphism with
continuous inverse that commutes with the conjugate-linear involutions.

See more: standard textbooks
-/
def Isomorphic (ξ η : RealBundle X) : Prop :=
  ∃ h : ∀ x, ξ.bundle.E x ≃ₗ[ℂ] η.bundle.E x,
    Continuous (fun p : TotalSpace ℂ ξ.bundle.E =>
      (⟨p.proj, h p.proj p.snd⟩ : TotalSpace ℂ η.bundle.E)) ∧
    Continuous (fun p : TotalSpace ℂ η.bundle.E =>
      (⟨p.proj, (h p.proj).symm p.snd⟩ : TotalSpace ℂ ξ.bundle.E)) ∧
    ∀ {x y : X.carrier} (e : y = X.conj x) (v : ξ.bundle.E x),
      h y (ξ.conjMap e v) = η.conjMap e (h x v)

/-- The inducing map into the product of the two total spaces of a Whitney sum. -/
theorem sum_isInducing {B : Type} [TopologicalSpace B] (α β : ComplexVectorBundle B) :
    Topology.IsInducing fun p : TotalSpace ℂ (fun x => α.E x × β.E x) =>
      ((⟨p.1, p.2.1⟩ : TotalSpace ℂ α.E), (⟨p.1, p.2.2⟩ : TotalSpace ℂ β.E)) :=
  Topology.IsInducing.induced _

/-- The Whitney sum of Real bundles.

See more: standard textbooks
-/
def whitneySum (ξ η : RealBundle X) : RealBundle X where
  bundle := ξ.bundle.whitneySum η.bundle
  conjMap e :=
    { toFun := fun v => (ξ.conjMap e v.1, η.conjMap e v.2)
      map_add' := fun v w => Prod.ext (map_add (ξ.conjMap e) v.1 w.1) (map_add (η.conjMap e) v.2 w.2)
      map_smul' := fun c v => Prod.ext (LinearMap.map_smulₛₗ (ξ.conjMap e) c v.1)
        (LinearMap.map_smulₛₗ (η.conjMap e) c v.2) }
  conjMap_conjMap e e' v :=
    Prod.ext (ξ.conjMap_conjMap e e' v.1) (η.conjMap_conjMap e e' v.2)
  continuous_conjMap :=
    (sum_isInducing ξ.bundle η.bundle).continuous_iff.2
      ((ξ.continuous_conjMap.comp
          (continuous_fst.comp (sum_isInducing ξ.bundle η.bundle).continuous)).prodMk
        (η.continuous_conjMap.comp
          (continuous_snd.comp (sum_isInducing ξ.bundle η.bundle).continuous)))

/-- The inducing map into the product of the base and the total space of a pullback. -/
theorem pullback_isInducing {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (α : ComplexVectorBundle B) :
    Topology.IsInducing fun p : TotalSpace ℂ (ComplexVectorBundle.pullback f α).E =>
      (p.proj, (⟨f p.proj, p.snd⟩ : TotalSpace ℂ α.E)) :=
  Topology.IsInducing.induced _

/-- The pullback of a Real bundle along an equivariant map.

See more: standard textbooks
-/
def pullback (f : C(W.carrier, X.carrier)) (hf : ∀ w, f (W.conj w) = X.conj (f w))
    (ξ : RealBundle X) : RealBundle W where
  bundle := ComplexVectorBundle.pullback f ξ.bundle
  conjMap {w z} e := ξ.conjMap (show f z = X.conj (f w) by rw [e, hf])
  conjMap_conjMap e e' v := ξ.conjMap_conjMap _ _ v
  continuous_conjMap := by
    refine (pullback_isInducing f ξ.bundle).continuous_iff.2
      ((W.conj.continuous.comp
        (continuous_fst.comp (pullback_isInducing f ξ.bundle).continuous)).prodMk ?_)
    refine (ξ.continuous_conjMap.comp
      (continuous_snd.comp (pullback_isInducing f ξ.bundle).continuous)).congr fun p => ?_
    have key : ∀ (y : X.carrier) (h : y = X.conj (f p.proj)),
        (⟨y, ξ.conjMap h p.snd⟩ : TotalSpace ℂ ξ.bundle.E) =
          ⟨X.conj (f p.proj), ξ.conjMap rfl p.snd⟩ := by
      rintro _ rfl
      rfl
    exact (key _ (hf p.proj)).symm

end RealBundle

/-- The relations that make a class additive on Whitney sums. -/
def realKRelations (X : RealSpace) : AddSubgroup (FreeAbelianGroup (RealBundle X)) :=
  AddSubgroup.closure {a | ∃ ζ ξ η : RealBundle X, ζ.Isomorphic (ξ.whitneySum η) ∧
    a = .of ζ - .of ξ - .of η}

/-- The group `KR(X)`: the Grothendieck group of isomorphism classes of Real vector bundles under
Whitney sum, presented by a generator for each bundle and the relation `[ζ] = [ξ] + [η]` whenever
`ζ` is isomorphic to `ξ ⊕ η`.

See more: standard textbooks
-/
abbrev KR (X : RealSpace) : Type 1 := FreeAbelianGroup (RealBundle X) ⧸ realKRelations X

/-- The class of a Real bundle in `KR`.

See more: standard textbooks
-/
def KR.of {X : RealSpace} (ξ : RealBundle X) : KR X :=
  QuotientAddGroup.mk (FreeAbelianGroup.of ξ)

/-- The homomorphism `KR(X) → KR(W)` of an equivariant map `W → X`.

See more: standard textbooks
-/
def KR.pullback {X W : RealSpace} (f : C(W.carrier, X.carrier))
    (hf : ∀ w, f (W.conj w) = X.conj (f w)) : KR X →+ KR W :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun ξ => KR.of (RealBundle.pullback f hf ξ)) <| by
    rw [realKRelations, AddSubgroup.closure_le]
    rintro _ ⟨ζ, ξ, η, ⟨h, h₁, h₂, h₃⟩, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_sub, FreeAbelianGroup.lift_apply_of,
      FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, KR.of, KR.of, KR.of,
      ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
    refine AddSubgroup.subset_closure
      ⟨_, _, _, ⟨fun w => h (f w), ?_, ?_, fun e v => h₃ _ v⟩, rfl⟩
    · refine (RealBundle.sum_isInducing _ _).continuous_iff.2
        (Continuous.prodMk ?_ ?_)
      · refine (RealBundle.pullback_isInducing f _).continuous_iff.2
          ((continuous_fst.comp (RealBundle.pullback_isInducing f ζ.bundle).continuous).prodMk ?_)
        exact (continuous_fst.comp (RealBundle.sum_isInducing ξ.bundle η.bundle).continuous).comp
          (h₁.comp (continuous_snd.comp (RealBundle.pullback_isInducing f ζ.bundle).continuous))
      · refine (RealBundle.pullback_isInducing f _).continuous_iff.2
          ((continuous_fst.comp (RealBundle.pullback_isInducing f ζ.bundle).continuous).prodMk ?_)
        exact (continuous_snd.comp (RealBundle.sum_isInducing ξ.bundle η.bundle).continuous).comp
          (h₁.comp (continuous_snd.comp (RealBundle.pullback_isInducing f ζ.bundle).continuous))
    · refine (RealBundle.pullback_isInducing f ζ.bundle).continuous_iff.2 (Continuous.prodMk ?_ ?_)
      · exact continuous_fst.comp ((RealBundle.pullback_isInducing f ξ.bundle).continuous.comp
          (continuous_fst.comp (RealBundle.sum_isInducing (ComplexVectorBundle.pullback f ξ.bundle)
            (ComplexVectorBundle.pullback f η.bundle)).continuous))
      · have key : Continuous
            fun p : TotalSpace ℂ ((ComplexVectorBundle.pullback f ξ.bundle).whitneySum
              (ComplexVectorBundle.pullback f η.bundle)).E =>
            (⟨f p.proj, p.snd⟩ : TotalSpace ℂ (ξ.bundle.whitneySum η.bundle).E) := ?_
        · exact h₂.comp key
        refine (RealBundle.sum_isInducing ξ.bundle η.bundle).continuous_iff.2
          (Continuous.prodMk ?_ ?_)
        · exact continuous_snd.comp ((RealBundle.pullback_isInducing f ξ.bundle).continuous.comp
            (continuous_fst.comp (RealBundle.sum_isInducing (ComplexVectorBundle.pullback f ξ.bundle)
            (ComplexVectorBundle.pullback f η.bundle)).continuous))
        · exact continuous_snd.comp ((RealBundle.pullback_isInducing f η.bundle).continuous.comp
            (continuous_snd.comp (RealBundle.sum_isInducing (ComplexVectorBundle.pullback f ξ.bundle)
            (ComplexVectorBundle.pullback f η.bundle)).continuous))

/-- The relative group `KR(X, Y)`: the kernel of the restriction of `KR(X/Y)` to the basepoint.

See more: standard textbooks
-/
def relativeKR (X : RealSpace) (Y : Set X.carrier) (hY : Set.MapsTo X.conj Y Y) :
    AddSubgroup (KR (X.collapse Y hY)) :=
  (KR.pullback (X := X.collapse Y hY) (W := RealSpace.trivial PUnit.{1})
    (collapseBase X.carrier Y) fun _ => rfl).ker

/-- The subspace `X × S^{0,q} ∪ Y × B^{0,q}` of `X × B^{0,q}`. -/
def RealSpace.suspensionBoundary (X : RealSpace) (q : ℕ) (Y : Set X.carrier) :
    Set (X.prod (RealSpace.ball 0 q)).carrier :=
  {z | z.2 ∈ RealSpace.sphere 0 q ∨ z.1 ∈ Y}

/-- The boundary of a suspension is invariant under the involution. -/
theorem RealSpace.mapsTo_suspensionBoundary (X : RealSpace) (q : ℕ) (Y : Set X.carrier)
    (hY : Set.MapsTo X.conj Y Y) :
    Set.MapsTo (X.prod (RealSpace.ball 0 q)).conj (X.suspensionBoundary q Y)
      (X.suspensionBoundary q Y) := by
  rintro ⟨x, v⟩ (h | h)
  · left
    change ‖_‖ = 1
    change ‖_‖ = 1 at h
    refine Eq.trans ?_ h
    refine congrArg norm ?_
    ext i
    rcases i with j | j
    · exact j.elim0
    · rfl
  · exact Or.inr (hY h)

/-- The group `KR^{-q}(X, Y) = KR(X × B^{0,q}, X × S^{0,q} ∪ Y × B^{0,q})` of non-positive degree.

See more: standard textbooks
-/
def higherKR (q : ℕ) (X : RealSpace) (Y : Set X.carrier) (hY : Set.MapsTo X.conj Y Y) : Type 1 :=
  relativeKR _ _ (X.mapsTo_suspensionBoundary q Y hY)

instance (q : ℕ) (X : RealSpace) (Y : Set X.carrier) (hY : Set.MapsTo X.conj Y Y) :
    AddCommGroup (higherKR q X Y hY) :=
  inferInstanceAs (AddCommGroup (relativeKR _ _ (X.mapsTo_suspensionBoundary q Y hY)))

/-- The sphere `S^{p,r}` is invariant under the involution of the ball. -/
theorem RealSpace.mapsTo_sphere (p r : ℕ) :
    Set.MapsTo (RealSpace.ball p r).conj (RealSpace.sphere p r) (RealSpace.sphere p r) := by
  intro v h
  exact (RealSpace.norm_reverse p r v.1).trans h

/-- The group `KR^{-q}` of momentum space `ℝ^d` with compact supports, momentum space carrying
the involution `k ↦ -k`: it is `KR^{-q}(B^{d,0}, S^{d,0})`.

See more: kitaev-periodic-table-topological p.12
Convention: Atiyah's KR in degree -q, with trivial involution on the suspension ball, stands for Kitaev's group with q Clifford generators.
-/
abbrev momentumKR (q d : ℕ) : Type 1 :=
  higherKR q (RealSpace.ball d 0) (RealSpace.sphere d 0) (RealSpace.mapsTo_sphere d 0)

/-- The homomorphism of complex K-theory induced by a continuous map.

See more: standard textbooks
-/
def complexKPullback {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    ComplexKTheory B →+ ComplexKTheory A :=
  Algebra.GrothendieckAddGroup.lift (Algebra.GrothendieckAddGroup.of.comp (Vect.pullback f))

/-- The relative group `K(X, Y)` of complex K-theory: the kernel of the restriction of `K(X/Y)`
to the basepoint.

See more: standard textbooks
-/
def relativeK (X : Type) [TopologicalSpace X] (Y : Set X) :
    AddSubgroup (ComplexKTheory (Collapse X Y)) :=
  (complexKPullback (collapseBase X Y)).ker

/-- The group `K^{-q}(X, Y) = K(X × B^q, X × S^{q-1} ∪ Y × B^q)` of complex K-theory.

See more: standard textbooks
-/
def higherK (q : ℕ) (X : Type) [TopologicalSpace X] (Y : Set X) : Type 1 :=
  relativeK (X × Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1)
    {z | ‖(z.2 : EuclideanSpace ℝ (Fin q))‖ = 1 ∨ z.1 ∈ Y}

instance (q : ℕ) (X : Type) [TopologicalSpace X] (Y : Set X) : AddCommGroup (higherK q X Y) :=
  inferInstanceAs (AddCommGroup (relativeK (X × Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1)
    {z | ‖(z.2 : EuclideanSpace ℝ (Fin q))‖ = 1 ∨ z.1 ∈ Y}))

/-- The complex group of momentum space: `K(B^d × B^q, S^{d+q-1})`, the sphere being the boundary
of the product of the two balls.

See more: standard textbooks
-/
abbrev momentumK (q d : ℕ) : Type 1 :=
  higherK q (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    {v | ‖(v : EuclideanSpace ℝ (Fin d))‖ = 1}

end KTheory

end

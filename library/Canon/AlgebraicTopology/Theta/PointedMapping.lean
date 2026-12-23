import Canon.AlgebraicTopology.Theta.EndSpace

universe u

open CategoryTheory Opposite

namespace CategoryTheory.Theta

variable {n : ℕ}

/-- The components `(α_T)_T` of a pointed map `α : (C, x) → (D, y)` of pointed presheaves on
`Θ_n`, as a point of the product `∏_T C(C(T), D(T))`; the mapping space carries the topology
induced by this map.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 3.14, pdf p. 22.

Catalogue: qt-def-space-of-pointed-functors-between-pointed-n-categories. -/
def pointedMapComponents (P Q : PointedPresheaf.{u} n) (f : P ⟶ Q) :
    ∀ T : (Theta n)ᵒᵖ, C(P.1.obj T, Q.1.obj T) :=
  fun T => (f.1.app T).hom

/-- The space `Map_{∗/}(P, Q)` of `Q`-valued pointed functors: the pointed maps `P ⟶ Q` (natural
transformations carrying the point of `P` to the point of `Q`), with the topology induced by their
components in `∏_T C(P(T), Q(T))` (compact-open on each factor, product topology).
This is the strict hom of pointed presheaves: no Segal or univalence condition is asked of P or Q,
and it is not the derived mapping space in general (see the module header).
See more: Ayala–Francis, The cobordism hypothesis, Theorem 3.14, pdf p. 22; Corollary 3.16,
pdf p. 23.
Catalogue: qt-def-space-of-pointed-functors-between-pointed-n-categories. -/
def pointedMappingSpace (P Q : PointedPresheaf.{u} n) : TopCat.{u} :=
  letI : TopologicalSpace (P ⟶ Q) :=
    TopologicalSpace.induced (pointedMapComponents P Q) inferInstance
  TopCat.of (P ⟶ Q)

/-- A map into `Map_{∗/}(P, Q)` is continuous exactly when each of its components, into
`C(P(T), Q(T))`, is continuous.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 3.14, pdf p. 22.

Catalogue: qt-def-space-of-pointed-functors-between-pointed-n-categories. -/
theorem continuous_to_pointedMappingSpace_iff {X : Type*} [TopologicalSpace X]
    {P Q : PointedPresheaf.{u} n} (g : X → pointedMappingSpace P Q) :
    Continuous g ↔ ∀ T : (Theta n)ᵒᵖ, Continuous fun x => pointedMapComponents P Q (g x) T := by
  rw [← continuous_pi_iff]
  exact continuous_induced_rng

/-- Two pointed maps with the same components are equal.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 3.14, pdf p. 22.

Catalogue: qt-def-space-of-pointed-functors-between-pointed-n-categories. -/
theorem pointedMapComponents_injective (P Q : PointedPresheaf.{u} n) :
    Function.Injective (pointedMapComponents P Q) := fun _ _ h =>
  CategoryOfElements.ext _ _ _ (NatTrans.ext (funext fun T =>
    TopCat.hom_ext (congrFun h T)))

/-- Evaluation `Map_{∗/}(P, Q) → Q(T)`, `α ↦ α_T(a)`, at a point `a ∈ P(T)` (for `T = c_k`, a
k-morphism of `P`): a continuous map.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 3.14, pdf p. 22.

Catalogue: qt-def-space-of-pointed-functors-between-pointed-n-categories. -/
def pointedMapEval (P Q : PointedPresheaf.{u} n) (T : (Theta n)ᵒᵖ) (a : P.1.obj T) :
    C(pointedMappingSpace P Q, Q.1.obj T) where
  toFun f := pointedMapComponents P Q f T a
  continuous_toFun := (continuous_eval_const a).comp
    ((continuous_to_pointedMappingSpace_iff id).1 continuous_id T)

/-- Evaluation at the point of `P` is constant at the point of `Q`: every point of
`Map_{∗/}(P, Q)` is a pointed functor.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 3.14, pdf p. 22.

Catalogue: qt-def-space-of-pointed-functors-between-pointed-n-categories. -/
theorem pointedMapEval_basepoint (P Q : PointedPresheaf.{u} n) (f : pointedMappingSpace P Q) :
    pointedMapEval P Q (op (cell n 0 (Nat.zero_le n))) P.2 f = Q.2 := by
  change (f.1.app _).hom P.2 = Q.2
  exact f.2

/-- A pointed map `α : (C, x) → (D, y)` carries a k-morphism `m` of `C` whose source-target is
that of the k-fold identity of `x` to one whose source-target is that of the k-fold identity of
`y`.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 3.14, pdf p. 22.

Catalogue: qt-def-space-of-pointed-functors-between-pointed-n-categories. -/
theorem sourceTarget_pointedMap (P Q : PointedPresheaf.{u} n) (k : ℕ) (h : k ≤ n)
    (m : P.1.obj (op (cell n k h)))
    (hm : sourceTarget P.1 k h m =
      sourceTarget P.1 k h (identities P.1 0 k (Nat.zero_le k) h P.2))
    (f : pointedMappingSpace P Q) :
    sourceTarget Q.1 k h (pointedMapComponents P Q f _ m) =
      sourceTarget Q.1 k h (identities Q.1 0 k (Nat.zero_le k) h Q.2) := by
  have nat : ∀ z, sourceTarget Q.1 k h (f.1.app _ z) =
      (cellBoundarySpace n k h).obj.map f.1 (sourceTarget P.1 k h z) := fun z =>
    (congrArg (fun g => g z) ((cellBoundarySpace n k h).restrict.naturality f.1))
  change sourceTarget Q.1 k h (f.1.app _ m) = _
  rw [nat, hm, ← nat]
  congr 1
  change f.1.app _ (P.1.map _ P.2) = Q.1.map _ Q.2
  rw [NatTrans.naturality_apply]
  exact congrArg _ f.2

/-- The evaluation `ev_m : Map_{∗/}(P, Q) → kEnd_Q(y)`, `α ↦ α(m)`, at a k-endomorphism `m` of
the point `x` of `P` given strictly: `m ∈ P(c_k)` has the source-target of the k-fold identity of
`x` (as for the tangle `{0} ⊂ ℝᵏ` of `Tangᶠʳ_{n⊂n+k}`, whose j-morphisms for `j < k` are the
empty tangle alone). The path coordinate of `kEnd_Q(y)` is the constant path. A k-endomorphism
given with a non-constant path is not covered.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 3.14, pdf p. 22.

Catalogue: qt-def-space-of-pointed-functors-between-pointed-n-categories. -/
def pointedMapEvalEnd (P Q : PointedPresheaf.{u} n) (k : ℕ) (h : k ≤ n)
    (m : P.1.obj (op (cell n k h)))
    (hm : sourceTarget P.1 k h m =
      sourceTarget P.1 k h (identities P.1 0 k (Nat.zero_le k) h P.2)) :
    C(pointedMappingSpace P Q, endSpace Q.1 k h Q.2) where
  toFun f := ⟨(ContinuousMap.const unitInterval
      (sourceTarget Q.1 k h (identities Q.1 0 k (Nat.zero_le k) h Q.2)),
      pointedMapComponents P Q f _ m, PUnit.unit),
    (sourceTarget_pointedMap P Q k h m hm f).symm, rfl⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_const.prodMk ((pointedMapEval P Q _ m).continuous.prodMk continuous_const)) _

end CategoryTheory.Theta

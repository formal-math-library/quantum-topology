/-
Degree shifts across relabellings and adaptors of decorated surfaces.
-/
import Canon.Bridge.Proofs.CGP.State.GradedRelabel
import Canon.Bridge.Proofs.CGP.State.Multidegree
import Canon.Bridge.Proofs.CGP.State.SurfaceSum
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DegreeShiftMiddle
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.LeftUnit

/-!
# Degree shifts across relabellings and adaptors

A relabelling that carries the base points to the base points carries the shift by a function on
the components to the shift by that function read along the numbers of the base points, and the
relabelling of the image of a union keeps the numbers.  A cobordism of which every shift below by
one degree on all components is the shift above by that degree carries, beside an identity, the
shifts on the components to themselves.

## Main results

* `CGP.vector_relabel_degreeShift`: relabellings carry shifts of states.
* `CGP.DecoratedSurface.toOtherSum_basePoint`: the numbers of the components of a union.
* `CGP.isStateSpaceMap_vector_degreeShift_beside`: adaptors beside an identity carry shifts.
* `CGP.map_gradedMultidegreePart_eq_of_adaptor`: the parts of the graded spaces correspond.
-/

open scoped Manifold ContDiff

noncomputable section

namespace CGP

variable {r : ℕ} [r.AtLeastTwo] {R S T : Canon.DecoratedSurface r}

/-- A relabelling carries the shift of a state to the shift of the relabelled state. -/
theorem vector_relabel_degreeShift {P : Canon.StatePairing r} (hP : Canon.IsStatePairing P)
    (hZ : ∀ C : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r)
      (Canon.DecoratedSurface.empty r), ∃! z, C.IsZValue z)
    (W : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r) S)
    (L : Canon.DecoratedSurface.Relabelling S T) (σ : Fin T.numComponents ≃ Fin S.numComponents)
    (hσ : ∀ i, L.toDiffeomorph (S.basePoint (σ i)) = T.basePoint i)
    (ψ : Fin T.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    Canon.universalSpace.vector (P T) ((W.degreeShift fun j => ψ (σ.symm j)).relabel L) =
      Canon.universalSpace.vector (P T) ((W.relabel L).degreeShift ψ) :=
  hP.vector_eq_of_isDiffeomorphic hZ
    (W.isDiffeomorphic_degreeShift_relabel L (Canon.componentDegree_relabelling L σ hσ ψ))

/-- The relabelling of the image of a union keeps the numbers of the components. -/
theorem DecoratedSurface.toOtherSum_basePoint (S T : DecoratedSurface r)
    (i : Fin (S.numComponentsB + T.numComponentsB)) :
    (S.toOtherSum T).toDiffeomorph ((S.sum T).toOther.basePoint i) =
      (S.toOther.disjointUnion T.toOther).basePoint i := by
  show S.sumBase T i = S.toOther.sumBasePoint T.toOther i
  rw [Canon.DecoratedSurface.sumBasePoint, DecoratedSurface.sumBase]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply, finSumFinEquiv_symm_apply_castAdd, Sum.map_inl]
    exact Fin.addCases_left j
  · simp only [Function.comp_apply, finSumFinEquiv_symm_apply_natAdd, Sum.map_inr]
    exact Fin.addCases_right j

/-- The composite of a degree cylinder of one degree on all components with a cobordism is that
cobordism shifted by the degree. -/
theorem isComposite_degreeCylinder_const (M : Canon.DecoratedCobordism S T)
    (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    Canon.DecoratedCobordism.IsComposite (S.degreeCylinder fun _ => a) M
      (M.degreeShift fun _ => a) :=
  (Canon.DecoratedCobordism.isComposite_identityCylinder_left M).degreeShift_const a

variable
  (hC : ∀ {S T U : Canon.DecoratedSurface r} (M : Canon.DecoratedCobordism S T)
    (N : Canon.DecoratedCobordism T U), ∃ K, Canon.DecoratedCobordism.IsComposite M N K)
  (hU : ∀ {S T U : Canon.DecoratedSurface r} (M : Canon.DecoratedCobordism S T)
    (N : Canon.DecoratedCobordism T U) K K', Canon.DecoratedCobordism.IsComposite M N K →
      Canon.DecoratedCobordism.IsComposite M N K' → K.IsDiffeomorphic K')
  (hA : ∀ {R S T U : Canon.DecoratedSurface r} (M : Canon.DecoratedCobordism R S)
    (N : Canon.DecoratedCobordism S T) (L : Canon.DecoratedCobordism T U) MN NL K K',
      Canon.DecoratedCobordism.IsComposite M N MN → Canon.DecoratedCobordism.IsComposite MN L K →
        Canon.DecoratedCobordism.IsComposite N L NL →
          Canon.DecoratedCobordism.IsComposite M NL K' → K.IsDiffeomorphic K')

include hC hU hA in
/-- Beside an identity on the other side, a cobordism carries a shift below by one degree on all
its components to the shift above by that degree. -/
theorem isComposite_degreeShift_beside (G : Canon.DecoratedCobordism S T)
    {B : Canon.DecoratedSurface r}
    (b : Fin B.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    {W : Canon.DecoratedCobordism R (B.disjointUnion S)} {X}
    (hX : Canon.DecoratedCobordism.IsComposite W (B.identityCylinder.disjointSum G) X) :
    Canon.DecoratedCobordism.IsComposite (W.degreeShift (Fin.append b fun _ => a))
      (B.identityCylinder.disjointSum G) (X.degreeShift (Fin.append b fun _ => a)) := by
  have hK := (Canon.DecoratedCobordism.isDisjointUnion_disjointSum B.identityCylinder G).degreeShift
    b fun _ => a
  have h₂ := (Canon.DecoratedCobordism.isComposite_identityCylinder
      (B.degreeCylinder b)).disjointUnion
    (isComposite_degreeCylinder_const G a) (B.isDisjointUnion_degreeCylinder S b fun _ => a)
    (Canon.DecoratedCobordism.isDisjointUnion_disjointSum _ _) hK
  obtain ⟨Y, hY⟩ := hC (W.degreeShift (Fin.append b fun _ => a))
    (B.identityCylinder.disjointSum G)
  exact hY.of_isDiffeomorphic (Canon.DecoratedCobordism.isDiffeomorphic_refl _)
    (Canon.DecoratedCobordism.isDiffeomorphic_refl _)
    (hU _ _ _ _ ((W.isComposite_degreeCylinder _).assoc hC hA hY h₂) (hX.degreeShift _))

include hC hU hA in
/-- **An adaptor between spheres carries shifts of states.**  The map of the union of an identity
and a cobordism between connected surfaces takes the class of a shifted state to the class of the
composite, shifted by the same function. -/
theorem isStateSpaceMap_vector_degreeShift_beside {P : Canon.StatePairing r}
    (G : Canon.DecoratedCobordism S T) (hS : S.numComponents = 1) (hT : T.numComponents = 1)
    {B : Canon.DecoratedSurface r}
    {g : Canon.decoratedStateSpace P (B.disjointUnion S) →ₗ[ℂ]
      Canon.decoratedStateSpace P (B.disjointUnion T)}
    (hg : Canon.IsStateSpaceMap P (B.identityCylinder.disjointSum G) g)
    (ψ : Fin (B.numComponents + T.numComponents) → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    {W : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r) (B.disjointUnion S)} {X}
    (hX : Canon.DecoratedCobordism.IsComposite W (B.identityCylinder.disjointSum G) X) :
    g (Canon.universalSpace.vector (P _)
        (W.degreeShift fun i => ψ (Fin.cast (congrArg (B.numComponents + ·) (hS.trans hT.symm)) i))) =
      Canon.universalSpace.vector (P _) (X.degreeShift ψ) := by
  let t : Fin T.numComponents := ⟨0, hT.symm ▸ Nat.one_pos⟩
  have e₁ : (fun i : Fin (B.numComponents + T.numComponents) => ψ i) =
      Fin.append (fun j => ψ (Fin.castAdd _ j)) fun _ => ψ (Fin.natAdd _ t) :=
    funext fun i => Fin.addCases (fun j => by simp)
      (fun j => by
        rw [Fin.append_right]
        exact congrArg (fun j => ψ (Fin.natAdd _ j)) (Fin.ext (by have := j.isLt; omega))) i
  have e₂ : (fun i => ψ (Fin.cast (congrArg (B.numComponents + ·) (hS.trans hT.symm)) i)) =
      Fin.append (fun j => ψ (Fin.castAdd _ j)) fun _ : Fin S.numComponents =>
        ψ (Fin.natAdd _ t) :=
    funext fun i => Fin.addCases
      (fun j => by
        rw [Fin.append_left]
        exact congrArg ψ (Fin.ext rfl))
      (fun j => by
        rw [Fin.append_right]
        exact congrArg ψ (Fin.ext (by
          show B.numComponents + (j : ℕ) = B.numComponents + 0
          have := j.isLt
          omega))) i
  refine (congrArg (fun d => g (Canon.universalSpace.vector (P _) (W.degreeShift d))) e₂).trans ?_
  rw [(hg _).2 _ (isComposite_degreeShift_beside hC hU hA G _ _ hX)]
  exact congrArg (fun d => Canon.universalSpace.vector (P _) (X.degreeShift d)) e₁.symm

include hC hU hA in
/-- States with one class up to a shift keep it through a relabelling and an adaptor beside an
identity. -/
theorem vector_degreeShift_relabel_beside {P : Canon.StatePairing r}
    (hP : Canon.IsStatePairing P)
    (hZ : ∀ C : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r)
      (Canon.DecoratedSurface.empty r), ∃! z, C.IsZValue z)
    {A B : Canon.DecoratedSurface r} (L : Canon.DecoratedSurface.Relabelling A (B.disjointUnion S))
    (σ : Fin (B.numComponents + S.numComponents) ≃ Fin A.numComponents)
    (hσ : ∀ i, L.toDiffeomorph (A.basePoint (σ i)) = (B.disjointUnion S).basePoint i)
    {e : Canon.decoratedStateSpace P A ≃ₗ[ℂ] Canon.decoratedStateSpace P (B.disjointUnion S)}
    (he : ∀ W, e (Canon.universalSpace.vector (P _) W) =
      Canon.universalSpace.vector (P _) (W.relabel L))
    (G : Canon.DecoratedCobordism S T) (hS : S.numComponents = 1) (hT : T.numComponents = 1)
    {g : Canon.decoratedStateSpace P (B.disjointUnion S) →ₗ[ℂ]
      Canon.decoratedStateSpace P (B.disjointUnion T)}
    (hg : Canon.IsStateSpaceMap P (B.identityCylinder.disjointSum G) g)
    (ψ : Fin (B.numComponents + T.numComponents) → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    {W W' : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r) A}
    (hW : Canon.universalSpace.vector (P A) W' = Canon.universalSpace.vector (P A)
      (W.degreeShift fun i =>
        ψ (Fin.cast (congrArg (B.numComponents + ·) (hS.trans hT.symm)) (σ.symm i))))
    {X X' : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r) (B.disjointUnion T)}
    (hX : Canon.DecoratedCobordism.IsComposite (W.relabel L)
      (B.identityCylinder.disjointSum G) X)
    (hX' : Canon.DecoratedCobordism.IsComposite (W'.relabel L)
      (B.identityCylinder.disjointSum G) X') :
    Canon.universalSpace.vector (P _) X' = Canon.universalSpace.vector (P _) (X.degreeShift ψ) := by
  rw [← (hg _).2 _ hX', ← he, hW, he]
  exact (congrArg g (vector_relabel_degreeShift hP hZ W L σ hσ fun i =>
    ψ (Fin.cast (congrArg (B.numComponents + ·) (hS.trans hT.symm)) i))).trans
    (isStateSpaceMap_vector_degreeShift_beside hC hU hA G hS hT hg ψ hX)

include hC hU hA in
/-- **The parts of the multidegrees of the graded spaces through the adaptor.**  The space of
`S ⊔ Ŝ₋ₘ`, read in the other part of the library, relabelled as a union and carried by an adaptor of the
sphere, has the part of the multidegree `k` at the part of `-k`. -/
theorem map_gradedMultidegreePart_eq_of_adaptor [NeZero r] {P : Canon.StatePairing r}
    (hP : Canon.IsStatePairing P)
    (hZ : ∀ C : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r)
      (Canon.DecoratedSurface.empty r), ∃! z, C.IsZValue z)
    {S : DecoratedSurface r} {k : Fin S.numComponentsB → ℤ} {m m' : ℤ} (hm' : m' = -m)
    {e₀ : StateSpace r (S.sum (sphere r (-m))) ≃ₗ[ℂ]
      Canon.decoratedStateSpace P (S.sum (sphere r (-m))).toOther}
    {Φ : Filling (S.sum (sphere r (-m))) → Canon.DecoratedCobordism
      (Canon.DecoratedSurface.empty r) (S.sum (sphere r (-m))).toOther}
    (he₀ : ∀ (E : DecoratedSurface r) (hE : IsEmpty E.surface.carrier)
      (M : DecoratedCobordism E (S.sum (sphere r (-m)))),
      e₀ (StateSpace.of M) = Canon.universalSpace.vector (P _) (Φ ⟨⟨E, hE⟩, M⟩))
    (hshift : ∀ φ M, Canon.universalSpace.vector (P _) (Φ (M.degreeShift φ)) =
      Canon.universalSpace.vector (P _) ((Φ M).degreeShift fun i => -φ i))
    {e₁ : Canon.decoratedStateSpace P (S.sum (sphere r (-m))).toOther ≃ₗ[ℂ]
      Canon.decoratedStateSpace P (S.toOther.disjointUnion (sphere r (-m)).toOther)}
    (he₁ : ∀ W, e₁ (Canon.universalSpace.vector (P _) W) =
      Canon.universalSpace.vector (P _) (W.relabel (S.toOtherSum (sphere r (-m)))))
    (G : Canon.DecoratedCobordism (sphere r (-m)).toOther
      (Canon.DecoratedSurface.gradingSphere r (-m')))
    {g : Canon.decoratedStateSpace P (S.toOther.disjointUnion (sphere r (-m)).toOther) ≃ₗ[ℂ]
      Canon.decoratedStateSpace P
        (S.toOther.disjointUnion (Canon.DecoratedSurface.gradingSphere r (-m')))}
    (hg : Canon.IsStateSpaceMap P (S.toOther.identityCylinder.disjointSum G) g.toLinearMap)
    (hm : ∑ i, k i = m) :
    (gradedMultidegreePart S k m hm).map
        ((DirectSum.lof ℂ ℤ _ m').comp ((e₀.trans e₁).trans g).toLinearMap) =
      Canon.gradedMultidegreePart P S.toOther fun i => -k i := by
  refine map_gradedMultidegreePart_eq (S' := S.toOther) hm'
    (Φ := fun M => (hC ((Φ M).relabel (S.toOtherSum (sphere r (-m))))
      (S.toOther.identityCylinder.disjointSum G)).choose) (fun E hE M => ?_) rfl (fun φ M => ?_)
    (fun ϕ => hP.exists_isStateSpaceMap hZ hU hA _) hm
  · exact ((congrArg (fun v => g (e₁ v)) (he₀ E hE M)).trans (congrArg g (he₁ _))).trans
      ((hg _).2 _ (hC _ _).choose_spec)
  · exact vector_degreeShift_relabel_beside hC hU hA hP hZ (S.toOtherSum (sphere r (-m)))
      (Equiv.refl _) (fun i => S.toOtherSum_basePoint _ i) he₁ G rfl rfl hg (fun i => -φ i)
      (hshift φ M) (hC _ _).choose_spec (hC _ _).choose_spec

end CGP

end

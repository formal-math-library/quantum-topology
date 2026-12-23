/-
Lemmas only: the changes of a perturbation that give its solutions a generic property.
-/
import Canon.Lemmas.BareCurves.ConjugateStructures
import Canon.Lemmas.BareCurves.Position
import Canon.Lemmas.BareCurves.Value.Basic
import Canon.Lemmas.BareCurves.Value.CurveEquiv

/-!
# Generic properties of curves

A perturbation whose solutions are regular on an open set of maps may be changed a little by smooth
fields of endomorphisms.  If the curves near the solutions move freely at enough points, almost all
changes give the solutions a generic property.

## Main definitions

* `BareCurves.IsTemplate`: the fields of endomorphisms.
* `BareCurves.movedField`: the almost complex structures moved by them.
* `BareCurves.IsRegularNear`: the solutions that are regular on an open set.
* `BareCurves.IsGeneric`: generic properties of curves.
* `BareCurves.IsAcross`: curves whose boundary is nowhere tangent to a vector field.
-/

open Filter Function Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

section Templates

variable {N : ℕ}

/-- **Templates**: smooth fields of endomorphisms with compact support off `L`. -/
structure IsTemplate (L : Set X) (R : Fin N → EndoField E X) : Prop where
  isSmoothEndoAt : ∀ j x, IsSmoothEndoAt (R j) x
  exists_support : ∃ C, IsCompact C ∧ Disjoint C L ∧ ∀ j, ∀ x ∉ C, R j x = 0

/-- The structure `J'`, moved by a combination of the fields `R`. -/
def movedField (R : Fin N → EndoField E X) (J' : EndoField E X) (c : Fin N → ℝ) : EndoField E X :=
  fun x => conjugateStructure (E := E) (structureAt J' x) (∑ j, c j • structureAt (R j) x)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The structure does not move if the combination is zero. -/
theorem movedField_eq {R : Fin N → EndoField E X} {J' : EndoField E X} {c : Fin N → ℝ} {x : X}
    (h : ∀ j, c j = 0 ∨ R j x = 0) : movedField R J' c x = J' x := by
  have h1 : ∑ j, c j • structureAt (R j) x = 0 := Finset.sum_eq_zero fun j _ => by
    obtain h | h := h j
    · rw [h, zero_smul]
    · rw [show structureAt (R j) x = 0 from h, smul_zero]
  rw [movedField, h1, conjugateStructure_zero]
  rfl

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Without coefficients the structure does not move. -/
theorem movedField_zero (R : Fin N → EndoField E X) (J' : EndoField E X) : movedField R J' 0 = J' :=
  funext fun _ => movedField_eq (by simp)

/-- The moved structures are a smooth family where the sums of the identity and the combinations are
invertible. -/
theorem IsTemplate.isSmoothFamily_movedField [FiniteDimensional ℝ E] {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {L : Set X} {R : Fin N → EndoField E X}
    (hR : IsTemplate L R) {J' : P → EndoField E X} {e₀ : P} (hJ : IsSmoothFamily J' e₀)
    {c : Fin N → ℝ} (hc : ∀ x, IsUnit (1 + ∑ j, c j • structureAt (R j) x : E →L[ℝ] E)) :
    IsSmoothFamily (fun e : P × (Fin N → ℝ) => movedField R (J' e.1) e.2) (e₀, c) :=
  let ⟨_, hC, _, hRC⟩ := hR.exists_support
  isSmoothFamily_conjugateStructure_of_isUnit hJ hR.isSmoothEndoAt hC hRC hc

/-- Finitely many lists of templates are parts of one. -/
theorem exists_isTemplate_forall_subset {ι : Type} [Finite ι] {L : Set X} {N : ι → ℕ}
    {R : ∀ j, Fin (N j) → EndoField E X} (hR : ∀ j, IsTemplate L (R j)) :
    ∃ (N' : ℕ) (R' : Fin N' → EndoField E X), IsTemplate L R' ∧ ∀ j, range (R j) ⊆ range R' := by
  have := Fintype.ofFinite ι
  let e := (Fintype.equivFin (Σ j, Fin (N j))).symm
  choose C hC hCL hRC using fun j => (hR j).exists_support
  refine ⟨_, fun l => R (e l).1 (e l).2, ⟨fun l => (hR _).isSmoothEndoAt _, ⋃ j, C j,
    isCompact_iUnion hC, disjoint_iUnion_left.2 hCL, fun l x hx => hRC _ _ x fun h =>
      hx (mem_iUnion.2 ⟨_, h⟩)⟩, fun j => ?_⟩
  rintro _ ⟨l, rfl⟩
  refine ⟨e.symm ⟨j, l⟩, ?_⟩
  show R (e (e.symm ⟨j, l⟩)).1 (e (e.symm ⟨j, l⟩)).2 = _
  rw [e.apply_symm_apply]

end Templates

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

variable (J) in
/-- The property `G` is **generic** for curves near clean ones with the property `G₀`: it holds for
almost all members of families that move freely at the points of a compact set. -/
def IsGeneric (i : M → X) (G₀ G : BareMap (range i) → Prop) : Prop :=
  ∀ u : BareMap (range i), IsClean E u → G₀ u →
    IsMapFamily (fun _ : Fin 0 → ℝ => J) i univ (fun _ => u.toFun) →
    ∃ T : Set u.carrier, IsCompact T ∧
      (T ⊆ (𝓡∂ 2).boundary u.carrier ∨ T ⊆ (𝓡∂ 2).interior u.carrier) ∧
      ∀ (N : ℕ) (U : Set (Fin N → ℝ)) (w : (Fin N → ℝ) → u.carrier → X),
        IsMapFamily (fun _ => J) i U w → 0 ∈ U → w 0 = u.toFun →
        (∀ z ∈ U, ∀ p ∈ T, HasVelocities (E := E) i w z {p}) → ∃ U' ∈ 𝓝 (0 : Fin N → ℝ),
          ∀ᵐ z, z ∈ U' → ∀ (v : BareMap (range i)) (e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier),
            v.toFun ∘ e = w z → G v

variable (E) in
/-- The boundary of the curve `u` is **nowhere tangent** to the vector field `a`. -/
def IsAcross (a : ∀ m : M, TangentSpace (𝓡 3) m) (u : BareMap (range i)) : Prop :=
  ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ∀ m, i m = u.toFun p →
    LinearIndependent ℝ ![edgeDeriv E u.toFun p, threefoldDeriv i m (a m)]

variable [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  (closes : C(Circle, OrientedFrameBundle o) → Prop)

/-- The solution `u` of the perturbation is **regular on an open set** of maps: there the branches
that it solves are tamed almost complex structures of `X`, equal to `J` near the threefold. -/
def IsRegularNear (Λ : StaticFamily σ J (range i)) (u : BareMap (range i)) : Prop :=
  ∃ (J' : Fin Λ.number → Unit → EndoField E X) (s : Fin Λ.number → ℤˣ), Λ.IsFrozenNear () u J' ∧
    (∃ K, IsClosed K ∧ Disjoint K (range i) ∧ ∀ k, ∀ x ∉ K, J' k () x = J x) ∧
    ∀ k, u.IsHolomorphic (Λ.branch () u k) →
      σ.IsTamed (J' k ()) ∧ HasSignFor (J' k ()) i closes u.toFun (s k)

variable {closes}

/-- Solutions that are regular on an open set have a weight. -/
theorem IsRegularNear.exists_hasWeight {Λ : StaticFamily σ J (range i)} {u : BareMap (range i)}
    (h : IsRegularNear closes Λ u) (hu : ∃ k, u.IsHolomorphic (Λ.branch () u k)) :
    ∃ w, HasWeight closes Λ () u w := by
  obtain ⟨J', s, hJ', -, hs⟩ := h
  exact ⟨_, J', s, hJ', hu, fun k hk => (hs k hk).2, rfl⟩

/-- Curves with a sign are holomorphic. -/
theorem HasSignFor.isHolomorphic {u : BareMap (range i)} {s : ℤˣ}
    (h : HasSignFor J i closes u.toFun s) : u.IsHolomorphic fun _ => J := by
  refine ⟨h.contMDiff, fun p => ?_⟩
  have ht : turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 := by
    ext k
    fin_cases k <;> simp [turn]
  exact ht ▸ h.1 p (EuclideanSpace.single 1 1)

end BareCurves

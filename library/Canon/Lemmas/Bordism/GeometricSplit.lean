/-
Diffeomorphisms of disjoint unions of one-manifolds that carry a circle to a circle, as
isomorphisms of the bordism category.
-/
import Canon.Lemmas.Bordism.CircleMorphisms
import Canon.Lemmas.Bordism.ModelStep

/-!
# Splitting a circle off a geometric isomorphism

An isomorphism of the bordism category of closed oriented one-manifolds is *geometric*
(`BordismB.IsGeometric`) when it is the class of an orientation-preserving diffeomorphism.  This
file decomposes the geometric isomorphisms whose target ends in a circle: the circle comes from
one of the summands of the source, and the isomorphism is a geometric isomorphism of the rest
whiskered by the circle, up to associators and a braiding.

## Main results

* `BordismB.IsGeometric.exists_split`: a geometric isomorphism `X ⊗ R ≅ M₁ ⊗ S¹` splits off the
  circle from `X` or from `R`.
* `BordismB.IsGeometric.exists_front`: a geometric isomorphism `(S¹)^{⊗(n+1)} ≅ X' ⊗ S¹` is a
  geometric automorphism of the tensor power, followed by a geometric isomorphism of the last
  `n` circles and the braiding.
* `BordismB.IsGeometric.isEmpty_of_unit`: a manifold geometrically isomorphic to the unit object
  is empty.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-! ### Calculus of the classes attached to diffeomorphisms -/

section Coherence

variable {m : ℕ} {M N P M' N' : ClosedOrientedManifold m}

/-- The composite of the classes attached to two diffeomorphisms, in the bordism category. -/
theorem ofDiffeo_comp_ofDiffeo' (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ P.carrier)
    (hg : N.orientation.Preserves P.orientation g) :
    ((Hom.ofDiffeo f hf : M ⟶ N) ≫ (Hom.ofDiffeo g hg : N ⟶ P) : M ⟶ P) =
      Hom.ofDiffeo (f.trans g) (preserves_trans hf hg) :=
  Hom.ofDiffeo_comp_ofDiffeo f hf g hg

/-- Whiskering on the right the class attached to a diffeomorphism. -/
theorem whiskerRight_ofDiffeo (d : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hd : M.orientation.Preserves N.orientation d) (X : ClosedOrientedManifold m) :
    ((Hom.ofDiffeo d hd : M ⟶ N) ▷ X : M ⊗ X ⟶ N ⊗ X) =
      Hom.ofDiffeo (sumCongr d (Diffeomorph.refl (𝓡 m) X.carrier ∞))
        (preserves_sumCongr hd (preserves_refl X)) :=
  Hom.ofDiffeo_tensor_ofDiffeo d hd _ (preserves_refl X)

/-- Whiskering a geometric isomorphism on the right gives a geometric isomorphism. -/
theorem IsGeometric.whiskerRight {φ : M ≅ N} (hφ : IsGeometric φ) (X : ClosedOrientedManifold m) :
    IsGeometric (whiskerRightIso φ X) := by
  obtain ⟨d, hd, rfl⟩ := hφ
  exact ⟨sumCongr d (Diffeomorph.refl (𝓡 m) X.carrier ∞), preserves_sumCongr hd (preserves_refl X),
    Iso.ext (whiskerRight_ofDiffeo d hd X)⟩

/-- The braiding is geometric. -/
theorem isGeometric_braiding (X Y : ClosedOrientedManifold m) : IsGeometric (β_ X Y) :=
  ⟨_, _, rfl⟩

end Coherence

variable {M N L : ClosedOrientedManifold 1}

/-- The unit object of the bordism category is the empty manifold. -/
instance isEmpty_tensorUnit_carrier : IsEmpty (𝟙_ (ClosedOrientedManifold 1)).carrier :=
  inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)

/-! ### Splitting off a circle -/

/-- A closed oriented one-manifold splits off the circle through a given point: there is an
orientation-preserving diffeomorphism onto the disjoint union of a closed oriented one-manifold
and a circle which carries the point into the circle. -/
theorem ClosedOrientedManifold.exists_diffeomorph_sum_circle_of_point
    (Y : ClosedOrientedManifold 1) (y₀ : Y.carrier) :
    ∃ (Y' : ClosedOrientedManifold 1) (φ : Y.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (Y'.sum circle).carrier)
      (w₀ : circle.carrier),
      Y.orientation.Preserves (Y'.sum circle).orientation φ ∧ φ y₀ = Sum.inr w₀ := by
  have : LocallyConnectedSpace Y.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  let V : TopologicalSpace.Opens Y.carrier := ⟨connectedComponent y₀, isOpen_connectedComponent⟩
  let U : TopologicalSpace.Opens Y.carrier :=
    ⟨(connectedComponent y₀)ᶜ, isClosed_connectedComponent.isOpen_compl⟩
  have hU : IsClosed (U : Set Y.carrier) := isOpen_connectedComponent.isClosed_compl
  have hV : IsClosed (V : Set Y.carrier) := isClosed_connectedComponent
  have hUV : (V : Set Y.carrier) = (U : Set Y.carrier)ᶜ := (compl_compl _).symm
  have hc : ConnectedSpace V := Subtype.connectedSpace isConnected_connectedComponent
  obtain ⟨φ, hφ, hφV⟩ := exists_diffeomorph_sum_circle Y U V hU hV hUV hc
  obtain ⟨w₀, hw₀⟩ := hφV y₀ mem_connectedComponent
  exact ⟨Y.restrictOpens U hU, φ, w₀, hφ, hw₀⟩

/-- An orientation-preserving diffeomorphism `N ⊔ S¹ ≃ M₁ ⊔ S¹` which carries one point of the
last circle into the last circle has, in the bordism category, the class of the disjoint union
of an orientation-preserving diffeomorphism `N ≃ M₁` with the identity of the circle. -/
theorem exists_ofDiffeo_eq_whiskerRight_circle {N M₁ : ClosedOrientedManifold 1}
    (e : (N.sum circle).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (M₁.sum circle).carrier)
    (he : (N.sum circle).orientation.Preserves (M₁.sum circle).orientation e)
    {w₀ : circle.carrier}
    (h₀ : e (Sum.inr w₀) ∈ Set.range (Sum.inr : circle.carrier → M₁.carrier ⊕ circle.carrier)) :
    ∃ (f : N.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M₁.carrier) (hf : N.orientation.Preserves M₁.orientation f),
      (Hom.ofDiffeo e he : N ⊗ circle ⟶ M₁ ⊗ circle) =
        (Hom.ofDiffeo f hf : N ⟶ M₁) ▷ circle := by
  have : ConnectedSpace circle.carrier := connectedSpace_circle
  obtain ⟨w₁, hw₁⟩ := h₀
  obtain ⟨f₁, f₂, hf₁, hf₂, h⟩ := exists_sumCongr_of_mem_range_inl
    (M := circle) (N := N) (M' := circle) (N' := M₁)
    ((sumComm circle N).trans (e.trans (sumComm M₁ circle)))
    (preserves_trans (preserves_sumComm circle N)
      (preserves_trans he (preserves_sumComm M₁ circle)))
    (x₀ := w₀) ⟨w₁, congrArg Sum.swap hw₁⟩
  refine ⟨f₂, hf₂, ?_⟩
  have key : ∀ x, e x = sumCongr f₂ f₁ x := by
    intro x
    have hx : Sum.swap (e x) = sumCongr f₁ f₂ (Sum.swap x) := by
      rcases x with n | w
      · exact DFunLike.congr_fun h (Sum.inr n)
      · exact DFunLike.congr_fun h (Sum.inl w)
    have hx' : e x = Sum.swap (sumCongr f₁ f₂ (Sum.swap x)) :=
      (Sum.swap_swap (e x)).symm.trans (congrArg Sum.swap hx)
    rcases x with n | w <;> exact hx'
  rw [Hom.ofDiffeo_congr he (preserves_sumCongr hf₂ hf₁) key]
  have h1 : (Hom.ofDiffeo f₁ hf₁ : circle ⟶ circle) = 𝟙 circle := Hom.ofDiffeo_circle f₁ hf₁
  exact ((Hom.ofDiffeo_tensor_ofDiffeo f₂ hf₂ f₁ hf₁).symm.trans
    (congrArg (fun g => (Hom.ofDiffeo f₂ hf₂).tensor g) h1) :)

/-- A geometric isomorphism `X ⊔ R ≅ M₁ ⊔ S¹` splits off the last circle of its target: that
circle comes from a circle of `X` or from a circle of `R`, and after moving this circle to the
last place the isomorphism is the disjoint union of a geometric isomorphism onto `M₁` with the
identity of the circle. -/
theorem IsGeometric.exists_split {X R M₁ : ClosedOrientedManifold 1} {ψ : X ⊗ R ≅ M₁ ⊗ circle}
    (hψ : IsGeometric ψ) :
    (∃ (X' : ClosedOrientedManifold 1) (σ : X ≅ X' ⊗ circle) (ψ' : X' ⊗ R ≅ M₁),
      IsGeometric σ ∧ IsGeometric ψ' ∧
        ψ.hom = (σ.hom ▷ R) ≫ (α_ X' circle R).hom ≫ (X' ◁ (β_ circle R).hom) ≫
          (α_ X' R circle).inv ≫ (ψ'.hom ▷ circle)) ∨
    (∃ (R' : ClosedOrientedManifold 1) (σ : R ≅ R' ⊗ circle) (ψ' : X ⊗ R' ≅ M₁),
      IsGeometric σ ∧ IsGeometric ψ' ∧
        ψ.hom = (X ◁ σ.hom) ≫ (α_ X R' circle).inv ≫ (ψ'.hom ▷ circle)) := by
  obtain ⟨d, hd, rfl⟩ := hψ
  obtain ⟨c₀⟩ : Nonempty circle.carrier := ⟨(1 : Circle)⟩
  rcases hp : d.symm (Sum.inr c₀ : M₁.carrier ⊕ circle.carrier) with x₀ | r₀
  · left
    obtain ⟨X', φ, w₀, hφ, hw₀⟩ := exists_diffeomorph_sum_circle_of_point X x₀
    let τ : (X.sum R).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ ((X'.sum R).sum circle).carrier :=
      (sumCongr φ (Diffeomorph.refl (𝓡 1) R.carrier ∞)).trans ((sumAssoc X' circle R).trans
        ((sumCongr (Diffeomorph.refl (𝓡 1) X'.carrier ∞) (sumComm circle R)).trans
          (sumAssoc X' R circle).symm))
    have hτ : (X.sum R).orientation.Preserves ((X'.sum R).sum circle).orientation τ :=
      preserves_trans (preserves_sumCongr hφ (preserves_refl R))
        (preserves_trans (preserves_sumAssoc X' circle R)
          (preserves_trans (preserves_sumCongr (preserves_refl X') (preserves_sumComm circle R))
            (preserves_sumAssoc_symm X' R circle)))
    have h1 : τ (Sum.inl x₀) = Sum.inr w₀ := by
      show (sumAssoc X' R circle).symm (sumCongr (Diffeomorph.refl (𝓡 1) X'.carrier ∞)
        (sumComm circle R) (sumAssoc X' circle R (Sum.inl (φ x₀)))) = Sum.inr w₀
      rw [hw₀]
      rfl
    have h2 : d (τ.symm (Sum.inr w₀)) = Sum.inr c₀ :=
      (congrArg d ((congrArg τ.symm h1).symm.trans (τ.symm_apply_apply (Sum.inl x₀)))).trans
        ((congrArg d hp).symm.trans (d.apply_symm_apply _))
    obtain ⟨f, hf, hfe⟩ := exists_ofDiffeo_eq_whiskerRight_circle (τ.symm.trans d)
      (preserves_trans (preserves_symm τ hτ) hd) (w₀ := w₀) ⟨c₀, h2.symm⟩
    refine ⟨X', isoOfDiffeo φ hφ, isoOfDiffeo f hf, isGeometric_isoOfDiffeo _ _,
      isGeometric_isoOfDiffeo _ _, ?_⟩
    rw [isoOfDiffeo_hom, isoOfDiffeo_hom, isoOfDiffeo_hom, ← hfe]
    simp only [associator_eq, braiding_eq, isoOfDiffeo_hom, isoOfDiffeo_inv, whiskerLeft_ofDiffeo,
      whiskerRight_ofDiffeo, ofDiffeo_comp_ofDiffeo']
    refine Hom.ofDiffeo_congr _ _ fun x => ?_
    exact (congrArg d (τ.symm_apply_apply x)).symm
  · right
    obtain ⟨R', φ, w₀, hφ, hw₀⟩ := exists_diffeomorph_sum_circle_of_point R r₀
    let τ : (X.sum R).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ ((X.sum R').sum circle).carrier :=
      (sumCongr (Diffeomorph.refl (𝓡 1) X.carrier ∞) φ).trans (sumAssoc X R' circle).symm
    have hτ : (X.sum R).orientation.Preserves ((X.sum R').sum circle).orientation τ :=
      preserves_trans (preserves_sumCongr (preserves_refl X) hφ)
        (preserves_sumAssoc_symm X R' circle)
    have h1 : τ (Sum.inr r₀) = Sum.inr w₀ := by
      show (sumAssoc X R' circle).symm (Sum.inr (φ r₀)) = Sum.inr w₀
      rw [hw₀]
      rfl
    have h2 : d (τ.symm (Sum.inr w₀)) = Sum.inr c₀ :=
      (congrArg d ((congrArg τ.symm h1).symm.trans (τ.symm_apply_apply (Sum.inr r₀)))).trans
        ((congrArg d hp).symm.trans (d.apply_symm_apply _))
    obtain ⟨f, hf, hfe⟩ := exists_ofDiffeo_eq_whiskerRight_circle (τ.symm.trans d)
      (preserves_trans (preserves_symm τ hτ) hd) (w₀ := w₀) ⟨c₀, h2.symm⟩
    refine ⟨R', isoOfDiffeo φ hφ, isoOfDiffeo f hf, isGeometric_isoOfDiffeo _ _,
      isGeometric_isoOfDiffeo _ _, ?_⟩
    rw [isoOfDiffeo_hom, isoOfDiffeo_hom, isoOfDiffeo_hom, ← hfe]
    simp only [associator_eq, isoOfDiffeo_inv, whiskerLeft_ofDiffeo, ofDiffeo_comp_ofDiffeo']
    refine Hom.ofDiffeo_congr _ _ fun x => ?_
    exact (congrArg d (τ.symm_apply_apply x)).symm

/-! ### A circle of a union of circles -/

/-- Moving a component to the front: for every point `p` of the union of `l + 1` circles there
is an orientation-preserving diffeomorphism of this union whose inverse carries `p` into the
first circle. -/
theorem exists_diffeomorph_symm_apply_eq_inl (l : ℕ)
    (p : (BraidRep.tensorPow circle (l + 1)).carrier) :
    ∃ (π : (BraidRep.tensorPow circle (l + 1)).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
        (BraidRep.tensorPow circle (l + 1)).carrier)
      (_ : (BraidRep.tensorPow circle (l + 1)).orientation.Preserves
        (BraidRep.tensorPow circle (l + 1)).orientation π),
      ∃ x : circle.carrier, π.symm p = (Sum.inl x :
        circle.carrier ⊕ (BraidRep.tensorPow circle l).carrier) := by
  induction l with
  | zero =>
    refine ⟨Diffeomorph.refl (𝓡 1) _ ∞, preserves_refl _, ?_⟩
    rcases p with x | q
    · exact ⟨x, rfl⟩
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) q
  | succ l ih =>
    rcases p with x | q
    · exact ⟨Diffeomorph.refl (𝓡 1) _ ∞, preserves_refl _, ⟨x, rfl⟩⟩
    · obtain ⟨π', hπ', y, hy⟩ := ih q
      refine ⟨(braidFirstDiffeo circle (BraidRep.tensorPow circle l)).trans
          (sumCongr (Diffeomorph.refl (𝓡 1) circle.carrier ∞) π'),
        preserves_trans (preserves_braidFirstDiffeo circle (BraidRep.tensorPow circle l))
          (preserves_sumCongr (preserves_refl circle) hπ'), y, ?_⟩
      change (braidFirstDiffeo circle (BraidRep.tensorPow circle l)).symm
        (Sum.inr (π'.symm q)) = _
      rw [hy]
      exact braidFirstDiffeo_symm_inr_inl circle (BraidRep.tensorPow circle l) y

/-- A diffeomorphism from the union of `n + 1` circles onto `X' ⊔ S¹` is, up to a
diffeomorphism of the union of circles, a diffeomorphism of the last `n` circles onto `X'`
beside the first circle, followed by the exchange of the two summands. -/
theorem IsGeometric.exists_front {n : ℕ} {X' : ClosedOrientedManifold 1}
    {σ : BraidRep.tensorPow circle (n + 1) ≅ X' ⊗ circle} (hσ : IsGeometric σ) :
    ∃ (π : BraidRep.tensorPow circle (n + 1) ≅ BraidRep.tensorPow circle (n + 1))
      (σ' : BraidRep.tensorPow circle n ≅ X'), IsGeometric π ∧ IsGeometric σ' ∧
        σ.hom = π.hom ≫ (circle ◁ σ'.hom) ≫ (β_ circle X').hom := by
  have : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  obtain ⟨d, hd, rfl⟩ := hσ
  obtain ⟨π₀, hπ₀, x, hx⟩ := exists_diffeomorph_symm_apply_eq_inl n
    (d.symm (Sum.inr (1 : Circle)))
  have hπs := preserves_symm π₀ hπ₀
  have hc := preserves_sumComm circle X'
  have hg : (circle.sum (BraidRep.tensorPow circle n)).orientation.Preserves
      (circle.sum X').orientation (π₀.trans (d.trans (sumComm X' circle))) :=
    preserves_trans hπ₀ (preserves_trans hd (preserves_sumComm X' circle))
  have h1 : π₀ (Sum.inl x) = d.symm (Sum.inr (1 : Circle)) :=
    (congrArg π₀ hx).symm.trans (π₀.apply_symm_apply _)
  have h2 : d (π₀ (Sum.inl x)) = Sum.inr (1 : Circle) :=
    (congrArg d h1).trans (d.apply_symm_apply _)
  have h₀ : (π₀.trans (d.trans (sumComm X' circle))) (Sum.inl x) ∈ Set.range
      (Sum.inl : circle.carrier → circle.carrier ⊕ X'.carrier) :=
    ⟨(1 : Circle), (congrArg (sumComm X' circle) h2).symm⟩
  obtain ⟨f₁, f₂, hf₁, hf₂, hfg⟩ := exists_sumCongr_of_mem_range_inl _ hg h₀
  have e1 : circle ◁ (Hom.ofDiffeo f₂ hf₂ : BraidRep.tensorPow circle n ⟶ X') =
      Hom.ofDiffeo (π₀.trans (d.trans (sumComm X' circle))) hg := by
    refine Eq.trans ?_ ((Hom.ofDiffeo_tensor_ofDiffeo f₁ hf₁ f₂ hf₂).trans
      (Hom.ofDiffeo_congr _ _ fun y => by rw [hfg]))
    exact congrArg (fun φ => Hom.tensor φ (Hom.ofDiffeo f₂ hf₂)) (Hom.ofDiffeo_circle f₁ hf₁).symm
  have h4 : ∀ z : X'.carrier ⊕ circle.carrier, sumComm circle X' (sumComm X' circle z) = z := by
    rintro (a | b) <;> rfl
  have e2 : (Hom.ofDiffeo π₀.symm hπs).comp
      ((Hom.ofDiffeo (π₀.trans (d.trans (sumComm X' circle))) hg).comp
        (Hom.ofDiffeo (sumComm circle X') hc)) = Hom.ofDiffeo d hd :=
    (congrArg (Hom.comp (Hom.ofDiffeo π₀.symm hπs))
      (Hom.ofDiffeo_comp_ofDiffeo _ hg _ hc)).trans
      ((Hom.ofDiffeo_comp_ofDiffeo _ hπs _ (preserves_trans hg hc)).trans
        (Hom.ofDiffeo_congr _ hd fun y =>
          (congrArg (fun z => sumComm circle X' (sumComm X' circle (d z)))
            (π₀.apply_symm_apply y)).trans (h4 (d y))))
  refine ⟨isoOfDiffeo π₀.symm hπs, isoOfDiffeo f₂ hf₂, isGeometric_isoOfDiffeo _ _,
    isGeometric_isoOfDiffeo _ _, ?_⟩
  exact e2.symm.trans (congrArg (fun t => (Hom.ofDiffeo π₀.symm hπs).comp
    (Hom.comp t (Hom.ofDiffeo (sumComm circle X') hc))) e1.symm)

/-- A geometric isomorphism from the unit object, the empty manifold, has an empty target. -/
theorem IsGeometric.isEmpty_of_unit {X : ClosedOrientedManifold 1}
    {φ : 𝟙_ (ClosedOrientedManifold 1) ≅ X} (hφ : IsGeometric φ) : IsEmpty X.carrier := by
  obtain ⟨d, -, -⟩ := hφ
  exact ⟨fun x => isEmptyElim (d.symm x)⟩

end BordismB

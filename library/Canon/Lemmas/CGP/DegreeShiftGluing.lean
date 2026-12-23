/-
Moving the degree shift of a decorated cobordism across a gluing.
-/
import Canon.CGP.CobordismGluing
import Canon.Lemmas.AlgebraicTopology.RelativeValues
import Canon.Lemmas.CGP.DegreeShift

/-!
# Degree shifts across a gluing

The gluing of two decorated cobordisms along a surface `S'` is relative to the base points of
`S'`, which are forgotten in the glued cobordism.  So the class of the gluing does not change
when the class of the first cobordism is changed by the coboundary of a function `φ` on the
components of its outgoing end and the class of the second one by the coboundary of the same
function on its incoming end.  Consequently, gluing with the degree shift of `M₁` is gluing
`M₁` with a shift of `M₂`.

The degree shifts of a cobordism form an action of the group of functions on the components,
and for a cobordism out of a surface without points a constant function acts trivially.

## Main results

* `CGP.DecoratedCobordism.degreeShift_zero`, `CGP.DecoratedCobordism.degreeShift_degreeShift`:
  the action of the group of functions.
* `CGP.DecoratedCobordism.degreeShift_const`: the shift of a cobordism out of the empty surface
  by a constant.
* `CGP.DecoratedCobordism.inShift`: the shift by a function on the components of the incoming
  end.
* `CGP.DecoratedCobordism.isGluing_degreeShift_iff`: a gluing with a degree shift of the first
  cobordism is a gluing with a shift of the second.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

namespace AlgebraicTopology

namespace relativeCohomology

universe u v w

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X] {A : Type v}
  [AddCommGroup A] [Module R A]

/-- The coboundary class of a sum of functions is the sum of the coboundary classes. -/
theorem coboundaryClass_add {S : Set X} (hS : ∀ x y : S, Joined x y → x = y) (g g' : X → A) :
    coboundaryClass R hS (g + g') = coboundaryClass R hS g + coboundaryClass R hS g' := by
  rw [coboundaryClass, coboundaryClass, coboundaryClass, ← Submodule.Quotient.mk_add]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change singularCoboundary R X A 0 (functionCochain A (g + g')) =
    singularCoboundary R X A 0 (functionCochain A g) +
      singularCoboundary R X A 0 (functionCochain A g')
  rw [← map_add]
  rfl

/-- Coboundary classes of two functions which agree on the relative set are equal. -/
theorem coboundaryClass_congr {S : Set X} (hS : ∀ x y : S, Joined x y → x = y) {g g' : X → A}
    (h : ∀ x ∈ S, g x = g' x) : coboundaryClass R hS g = coboundaryClass R hS g' :=
  eq_of_evalLoop_of_evalPath S _ _
    (fun x γ => by rw [evalLoop_coboundaryClass, evalLoop_coboundaryClass])
    fun x y hx hy γ => by
      rw [evalPath_coboundaryClass, evalPath_coboundaryClass, h x hx, h y hy]

end relativeCohomology

end AlgebraicTopology

namespace CGP

variable {r : ℕ} [NeZero r]

namespace DecoratedCobordism

variable {S S' S'' : DecoratedSurface r}

/-- Changing the class by a zero class changes nothing. -/
theorem addClass_eq_self (M : DecoratedCobordism S S')
    {e : relativeCohomology ℤ ↥(M.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      M.graph.basePoints 1} (h_in h_out h_loop) (he : e = 0) :
    M.addClass e h_in h_out h_loop = M := by
  subst he
  simp [addClass]

/-- Two changes of the class are the change by the sum. -/
theorem addClass_addClass (M : DecoratedCobordism S S')
    {e e' e'' : relativeCohomology ℤ ↥(M.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      M.graph.basePoints 1} (h₁ h₂ h₃ h₁' h₂' h₃' h₁'' h₂'' h₃'') (he : e'' = e + e') :
    (M.addClass e h₁ h₂ h₃).addClass e' h₁' h₂' h₃' = M.addClass e'' h₁'' h₂'' h₃'' := by
  subst he
  simp only [addClass]
  congr 1
  exact add_assoc _ _ _

/-- The degree shift by the zero function changes nothing. -/
theorem degreeShift_zero (M : DecoratedCobordism S S') : M.degreeShift 0 = M :=
  M.addClass_eq_self _ _ _ M.shiftClass_zero

/-- The function of a sum is the sum of the functions. -/
theorem outFunction_add (M : DecoratedCobordism S S')
    (φ ψ : Fin S'.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    M.outFunction (φ + ψ) = M.outFunction φ + M.outFunction ψ := by
  funext x
  simp only [Pi.add_apply, outFunction]
  split_ifs <;> simp

/-- Two degree shifts one after the other are the degree shift by the sum. -/
theorem degreeShift_degreeShift (M : DecoratedCobordism S S')
    (φ ψ : Fin S'.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (M.degreeShift φ).degreeShift ψ = M.degreeShift (φ + ψ) := by
  refine M.addClass_addClass _ _ _ _ _ _ _ _ _ ?_
  rw [shiftClass, shiftClass, outFunction_add, relativeCohomology.coboundaryClass_add]
  rfl

/-- Out of a surface without points, the degree shift by a constant changes nothing. -/
theorem degreeShift_const [IsEmpty S.surface.carrier] (M : DecoratedCobordism S S')
    (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) : M.degreeShift (fun _ => a) = M := by
  refine M.addClass_eq_self _ _ _ ?_
  rw [shiftClass, relativeCohomology.coboundaryClass_congr ℤ M.graph.eq_of_joined_basePoints
    (g' := fun _ => a)]
  · exact relativeCohomology.coboundaryClass_eq_zero ℤ _ fun _ _ _ => rfl
  · rintro x (⟨y, -, -⟩ | ⟨y, -, hy⟩)
    · exact isEmptyElim y
    · exact M.outFunction_outEnd _ hy

variable (N : DecoratedCobordism S' S'')
  (φ : Fin S'.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))

/-- The function on the complement of the graph of `N` which takes the value `φ i` at the points
of the `i`-th component of the incoming end, and the value `0` at the other points. -/
def inFunction (x : ↥(N.graph.support)ᶜ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
  open Classical in
  if h : ∃ y, N.toBordismB.inEnd y = (x : N.toBordismB.carrier) then
    φ (S'.componentIndex h.choose) else 0

/-- The value of the function at a point of the incoming end. -/
theorem inFunction_inEnd {x : ↥(N.graph.support)ᶜ} {y : S'.surface.carrier}
    (h : N.toBordismB.inEnd y = (x : N.toBordismB.carrier)) :
    N.inFunction φ x = φ (S'.componentIndex y) := by
  have hex : ∃ y, N.toBordismB.inEnd y = (x : N.toBordismB.carrier) := ⟨y, h⟩
  have hy : hex.choose = y := by
    have h1 : N.toBordismB.inEnd hex.choose = N.toBordismB.inEnd y := hex.choose_spec.trans h.symm
    exact (Prod.ext_iff.1 (N.toBordismB.injective_inCollar h1)).2
  rw [inFunction, dif_pos hex, hy]

/-- The function vanishes at the points of the outgoing end. -/
theorem inFunction_outEnd {x : ↥(N.graph.support)ᶜ} {y : S''.surface.carrier}
    (h : N.toBordismB.outEnd y = (x : N.toBordismB.carrier)) : N.inFunction φ x = 0 := by
  rw [inFunction, dif_neg]
  rintro ⟨y', hy'⟩
  exact Set.disjoint_left.1 N.toBordismB.disjoint_range ⟨_, hy'⟩ ⟨_, h⟩

/-- The **incoming shift** of `N` by the function `φ` on the components of its incoming end: the
decorated cobordism with the manifold, the graph and the weight of `N`, and with the class of
`N` plus the coboundary class of the function. -/
def inShift : DecoratedCobordism S' S'' :=
  N.addClass (relativeCohomology.coboundaryClass ℤ N.graph.eq_of_joined_basePoints
      (N.inFunction φ))
    (fun ι hι h => by
      rw [relativeCohomology.map_coboundaryClass ℤ S'.eq_of_joined_base]
      refine relativeCohomology.coboundaryClass_eq_zero ℤ _ fun x y hxy => ?_
      rw [Function.comp_apply, Function.comp_apply, N.inFunction_inEnd φ (h x).symm,
        N.inFunction_inEnd φ (h y).symm,
        S'.componentIndex_eq_of_joined (hxy.map continuous_subtype_val)])
    (fun ι hι h => by
      rw [relativeCohomology.map_coboundaryClass ℤ S''.eq_of_joined_base]
      refine relativeCohomology.coboundaryClass_eq_zero ℤ _ fun x y _ => ?_
      rw [Function.comp_apply, Function.comp_apply, N.inFunction_outEnd φ (h x).symm,
        N.inFunction_outEnd φ (h y).symm])
    fun _ γ => relativeCohomology.evalLoop_coboundaryClass ℤ _ _ γ

/-- Two incoming shifts one after the other are the incoming shift by the sum, and the shift by
zero changes nothing. -/
theorem inShift_inShift_neg : (N.inShift φ).inShift (-φ) = N := by
  have h0 : N.inFunction (φ + -φ) = 0 := by
    funext x
    rw [inFunction]
    split_ifs <;> simp
  have hadd : N.inFunction φ + N.inFunction (-φ) = N.inFunction (φ + -φ) := by
    funext x
    simp only [Pi.add_apply, inFunction]
    split_ifs <;> simp
  have h : relativeCohomology.coboundaryClass ℤ N.graph.eq_of_joined_basePoints
        (N.inFunction φ) +
      relativeCohomology.coboundaryClass ℤ N.graph.eq_of_joined_basePoints (N.inFunction (-φ)) =
      0 := by
    rw [← relativeCohomology.coboundaryClass_add, hadd, h0]
    exact relativeCohomology.coboundaryClass_eq_zero ℤ _ fun _ _ _ => rfl
  exact (N.addClass_addClass _ _ _ _ _ _ (fun _ _ _ => map_zero _) (fun _ _ _ => map_zero _)
    (fun _ _ => map_zero _) h.symm).trans (N.addClass_eq_self _ _ _ rfl)

/-- A degree shift of the first cobordism and the incoming shift of the second by the same
function glue to the same decorated cobordism. -/
theorem IsGluing.degreeShift_inShift {M : DecoratedCobordism S S'} {X : DecoratedCobordism S S''}
    (h : M.IsGluing N X) : (M.degreeShift φ).IsGluing (N.inShift φ) X := by
  classical
  obtain ⟨j₁, j₂, hj, hsupp, hfig, hsq, ⟨c, ⟨ι₁, hι₁, hv₁, hm₁⟩, ⟨ι₂, hι₂, hv₂, hm₂⟩,
    ⟨ι, hι, hv, hm⟩⟩, hw⟩ := h
  refine ⟨j₁, j₂, hj, hsupp, hfig, hsq, ?_, hw⟩
  have hBfin : ∀ x y : (X.graph.basePoints ∪
      Subtype.val ⁻¹' ((j₁ ∘ M.toBordismB.outEnd) '' range S'.base) :
      Set ↥(X.graph.support)ᶜ), Joined x y → x = y := by
    intro x y hxy
    have hfin : (X.graph.basePoints ∪
        Subtype.val ⁻¹' ((j₁ ∘ M.toBordismB.outEnd) '' range S'.base) :
        Set ↥(X.graph.support)ᶜ).Finite :=
      ((((finite_range S.base).image _).union ((finite_range S''.base).image _)).preimage
        Subtype.val_injective.injOn).union
        (((finite_range S'.base).image _).preimage Subtype.val_injective.injOn)
    have := finite_coe_iff.2 hfin
    exact eq_of_joined_of_totallyDisconnectedSpace x y hxy
  -- the function which is `φ` at the base points of the middle surface
  let F : ↥(X.graph.support)ᶜ → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := fun z =>
    if h : ∃ i, j₁ (M.toBordismB.outEnd (S'.base i)) = (z : X.toBordismB.carrier) then φ h.choose
    else 0
  have hinj : ∀ i k, j₁ (M.toBordismB.outEnd (S'.base i)) = j₁ (M.toBordismB.outEnd (S'.base k)) →
      i = k := by
    intro i k hik
    have h2 : j₁ (M.toBordismB.outEnd (S'.base k)) = j₂ (N.toBordismB.inEnd (S'.base k)) :=
      (hj.eq_iff _ _).2 ⟨_, rfl, rfl⟩
    obtain ⟨y, hy, hy'⟩ := (hj.eq_iff _ _).1 (hik.trans h2)
    have e1 := (Prod.ext_iff.1 (M.toBordismB.injective_outCollar hy)).2
    have e2 := (Prod.ext_iff.1 (N.toBordismB.injective_inCollar hy')).2
    have e3 : S'.base i = S'.base k := e1.trans e2.symm
    rw [← S'.componentIndex_base i, e3, S'.componentIndex_base]
  have hF : ∀ (z : ↥(X.graph.support)ᶜ) i,
      j₁ (M.toBordismB.outEnd (S'.base i)) = (z : X.toBordismB.carrier) → F z = φ i := by
    intro z i hi
    have hex : ∃ i, j₁ (M.toBordismB.outEnd (S'.base i)) = (z : X.toBordismB.carrier) := ⟨i, hi⟩
    show dite _ _ _ = _
    rw [dif_pos hex, hinj _ _ (hex.choose_spec.trans hi.symm)]
  have hF0 : ∀ z : ↥(X.graph.support)ᶜ,
      (¬ ∃ i, j₁ (M.toBordismB.outEnd (S'.base i)) = (z : X.toBordismB.carrier)) → F z = 0 :=
    fun z hz => dif_neg hz
  -- the points of the incoming end of `M` and the outgoing end of `N` are not on the seam
  have hin0 : ∀ (z : ↥(X.graph.support)ᶜ) x,
      (z : X.toBordismB.carrier) = j₁ (M.toBordismB.inEnd x) → F z = 0 := by
    refine fun z x hz => hF0 z fun ⟨i, hi⟩ => ?_
    have h2 : j₁ (M.toBordismB.inEnd x) = j₂ (N.toBordismB.inEnd (S'.base i)) :=
      (hz.symm.trans hi.symm).trans ((hj.eq_iff _ _).2 ⟨_, rfl, rfl⟩)
    obtain ⟨y, hy, -⟩ := (hj.eq_iff _ _).1 h2
    exact Set.disjoint_left.1 M.toBordismB.disjoint_range ⟨_, rfl⟩ ⟨_, hy.symm⟩
  have hout0 : ∀ (z : ↥(X.graph.support)ᶜ) x,
      (z : X.toBordismB.carrier) = j₂ (N.toBordismB.outEnd x) → F z = 0 := by
    refine fun z x hz => hF0 z fun ⟨i, hi⟩ => ?_
    obtain ⟨y, -, hy⟩ := (hj.eq_iff _ _).1 (hi.trans hz)
    exact Set.disjoint_left.1 N.toBordismB.disjoint_range ⟨_, rfl⟩ ⟨_, hy⟩
  refine ⟨c + relativeCohomology.coboundaryClass ℤ hBfin F, ⟨ι₁, hι₁, hv₁, ?_⟩,
    ⟨ι₂, hι₂, hv₂, ?_⟩, ⟨ι, hι, hv, ?_⟩⟩
  · refine (map_add _ _ _).trans (congrArg₂ (· + ·) hm₁
      ((relativeCohomology.map_coboundaryClass ℤ M.graph.eq_of_joined_basePoints _ _ _ _).trans
        (relativeCohomology.coboundaryClass_congr ℤ _ ?_)))
    rintro x (⟨y, -, hy⟩ | ⟨_, ⟨i, rfl⟩, hy⟩)
    · rw [Function.comp_apply, M.outFunction_inEnd φ hy, hin0 _ y (by rw [hv₁, hy])]
    · rw [Function.comp_apply, M.outFunction_outEnd φ hy, S'.componentIndex_base,
        hF _ i (by rw [hv₁, hy])]
  · refine (map_add _ _ _).trans (congrArg₂ (· + ·) hm₂
      ((relativeCohomology.map_coboundaryClass ℤ N.graph.eq_of_joined_basePoints _ _ _ _).trans
        (relativeCohomology.coboundaryClass_congr ℤ _ ?_)))
    rintro x (⟨_, ⟨i, rfl⟩, hy⟩ | ⟨y, -, hy⟩)
    · rw [Function.comp_apply, N.inFunction_inEnd φ hy, S'.componentIndex_base,
        hF _ i (by rw [hv₂, ← hy]; exact (hj.eq_iff _ _).2 ⟨_, rfl, rfl⟩)]
    · rw [Function.comp_apply, N.inFunction_outEnd φ hy, hout0 _ y (by rw [hv₂, hy])]
  · refine (map_add _ _ _).trans ((congrArg₂ (· + ·) hm
      ((relativeCohomology.map_coboundaryClass ℤ X.graph.eq_of_joined_basePoints _ _ _ _).trans
        ((relativeCohomology.coboundaryClass_congr ℤ _ (g' := fun _ => 0) ?_).trans
          (relativeCohomology.coboundaryClass_eq_zero ℤ _ fun _ _ _ => rfl)))).trans (add_zero _))
    rintro x (⟨y, -, hy⟩ | ⟨y, -, hy⟩)
    · obtain ⟨ε, hε, hin⟩ := hj.exists_inCollar
      refine hin0 _ y ?_
      rw [hv, id, ← hy]
      exact (hin (Manifold.halfLineMk 0, y) (by simpa [Manifold.halfLineMk] using hε)).symm
    · obtain ⟨ε, hε, hout⟩ := hj.exists_outCollar
      refine hout0 _ y ?_
      rw [hv, id, ← hy]
      exact (hout (Manifold.halfLineMk 0, y) (by simpa [Manifold.halfLineMk] using hε)).symm

/-- A gluing with a degree shift of the first cobordism is a gluing of the first cobordism with
an incoming shift of the second. -/
theorem isGluing_degreeShift_iff {M : DecoratedCobordism S S'} {X : DecoratedCobordism S S''} :
    (M.degreeShift φ).IsGluing N X ↔ M.IsGluing (N.inShift (-φ)) X := by
  constructor
  · intro h
    have h' := h.degreeShift_inShift N (-φ)
    rwa [degreeShift_degreeShift, add_neg_cancel, degreeShift_zero] at h'
  · intro h
    have h' := h.degreeShift_inShift (N.inShift (-φ)) φ
    have e := N.inShift_inShift_neg (-φ)
    rw [neg_neg] at e
    rwa [e] at h'

end DecoratedCobordism

end CGP

import Canon.Lemmas.CobordismGeneral.Localisation.Components
import Canon.Lemmas.FurtherTheory.InfinityCat.NDeltaTransformations
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianOfComposite
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.FamilyTransport
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.RelativeNerveConeAdjoint

/-!
# CoCartesian edges in two directions

Let an infinity-category `X` lie over `S` and over `T`.  Transport along arrows that are coCartesian
over `T` and constant over `S` preserves the edges that are coCartesian over `S` and constant over
`T`.

## Main results

* `ComplementaryLemmas.InducedAction.isCoCartesianEdge_end`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace ComplementaryLemmas.InducedAction

variable {X S T : SSet.{u}} {a : X ⟶ S} {b : X ⟶ T}

/-- An inner fibration stays one if a map to the nerve of a category is added. -/
theorem innerFibration_lift {D : Type u} [Category.{0} D] (a : X ⟶ S) [InnerFibration a]
    (b : X ⟶ nerve D) : InnerFibration (lift a b) := by
  rw [innerFibration_iff]
  intro A B ι hι
  obtain @⟨n, i, h0, hn⟩ := id hι
  constructor
  intro σ τ sq
  have sq' : CommSq σ Λ[n + 2, i].ι a (τ ≫ fst _ _) :=
    ⟨by rw [← sq.w_assoc, lift_fst]⟩
  have := ((innerFibration_iff a).1 inferInstance _ hι).sq_hasLift sq'
  refine ⟨⟨⟨sq'.lift, sq'.fac_left, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩⟩⟩
  · rw [Category.assoc, lift_fst, sq'.fac_right]
  · refine hom_ext_of_subcomplex _ (horn.spineId i h0 hn) rfl ?_
    rw [Category.assoc, lift_snd, ← Category.assoc, sq'.fac_left, ← sq.w_assoc, lift_snd]

variable [Quasicategory S] [Quasicategory T] [InnerFibration (lift a b)]

/-- An edge that is constant over `T` is coCartesian over `S` exactly when it is over both. -/
theorem isCoCartesianEdge_lift_iff_left {e : X _⦋1⦌} (he : T.IsInvertibleEdge (b.app _ e)) :
    IsCoCartesianEdge (lift a b) e ↔ IsCoCartesianEdge a e := by
  have := innerFibration_fst S T
  have := quasicategory_of_innerFibration (fst S T)
  have h : IsCoCartesianEdge (fst S T) ((lift a b).app _ e) :=
    isCoCartesianEdge_fst_of_invertible he
  refine ⟨fun h' => ?_, fun h' => IsCoCartesianEdge.of_comp (q := fst S T) inferInstance ?_ h⟩
  · have := h'.comp_of_app h
    rwa [lift_fst] at this
  · rwa [lift_fst]

/-- An edge that is constant over `S` is coCartesian over `T` exactly when it is over both. -/
theorem isCoCartesianEdge_lift_iff_right {e : X _⦋1⦌} (he : S.IsInvertibleEdge (a.app _ e)) :
    IsCoCartesianEdge (lift a b) e ↔ IsCoCartesianEdge b e := by
  have := innerFibration_fst S T
  have := quasicategory_of_innerFibration (fst S T)
  have h : IsCoCartesianEdge (snd S T) ((lift a b).app _ e) :=
    isCoCartesianEdge_snd_of_invertible he
  refine ⟨fun h' => ?_, fun h' => IsCoCartesianEdge.of_comp (q := snd S T) inferInstance ?_ h⟩
  · have := h'.comp_of_app h
    rwa [lift_snd] at this
  · rwa [lift_snd]

/-- **Transport in one direction preserves coCartesian edges in the other.** -/
theorem isCoCartesianEdge_end {K : SSet.{u}} {G : K ⊗ Δ[1] ⟶ X}
    (hG : ∀ k, IsCoCartesianEdge b (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G)))
    (hG' : ∀ k, S.IsInvertibleEdge (a.app _ (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G))))
    {e : K _⦋1⦌} (he : IsCoCartesianEdge a ((ι₀ ≫ G).app _ e))
    (h₀ : T.IsInvertibleEdge (b.app _ ((ι₀ ≫ G).app _ e)))
    (h₁ : T.IsInvertibleEdge (b.app _ ((ι₁ ≫ G).app _ e))) :
    IsCoCartesianEdge a ((ι₁ ≫ G).app _ e) := by
  have := innerFibration_fst S T
  have := quasicategory_of_innerFibration (fst S T)
  have hp : InnerFibration (lift a b) := inferInstance
  rw [← isCoCartesianEdge_lift_iff_left (b := b) h₀] at he
  rw [← isCoCartesianEdge_lift_iff_left (b := b) h₁]
  have hvert : ∀ x : K _⦋0⦌, IsCoCartesianEdge (lift a b)
      (G.app _ (K.σ 0 x, yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) := fun x => by
    have h := (isCoCartesianEdge_lift_iff_right (b := b) (hG' x)).2 (hG x)
    rwa [yonedaEquiv_comp, show yonedaEquiv (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u}))) =
      (K.σ 0 x, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) from
        Prod.ext (yonedaEquiv_const_one x) rfl] at h
  have hdiag := IsCoCartesianEdge.long_of_triangle hp (G.app _ (cylinderUpper e))
    (by rw [← δ_naturality_apply, δ_two_cylinderUpper]; exact he)
    (by rw [← δ_naturality_apply, δ_zero_cylinderUpper]; exact hvert _)
  rw [← δ_naturality_apply, δ_one_cylinderUpper] at hdiag
  have hlow := IsCoCartesianEdge.second_of_triangle hp (G.app _ (cylinderLower e))
    (by rw [← δ_naturality_apply, δ_two_cylinderLower]; exact hvert _)
    (by rw [← δ_naturality_apply, δ_one_cylinderLower]; exact hdiag)
  rw [← δ_naturality_apply, δ_zero_cylinderLower] at hlow
  exact hlow

/-! ### Fibres over the simplex category -/

/-- An invertible edge of the nerve of the opposite of the simplex category is an identity. -/
theorem eq_σ_of_isInvertibleEdge {e : (NDelta.{u} 1) _⦋1⦌}
    (he : (NDelta.{u} 1).IsInvertibleEdge e) :
    e = (NDelta.{u} 1).σ 0 ((NDelta.{u} 1).δ 1 e) := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have : IsIso f := (isInvertibleEdge_nerve_mk_iff f).1
    (CobordismGeneral.Localisation.isInvertibleEdge_mk' he)
  rw [FurtherTheory.mk₁_eq_σ_of_isIso f]
  exact congrArg ((NDelta.{u} 1).σ 0)
    (δ_comp_σ_succ_apply (S := NDelta.{u} 1) (n := 0) (i := 0) (nerveEquiv.symm x)).symm

section Fibres

variable {X : SSet.{u}} {a b : X ⟶ NDelta.{u} 1} (ha : IsCoCartesianFibration a)
  (hab : ∀ e, IsCoCartesianEdge a e → (NDelta.{u} 1).IsInvertibleEdge (b.app _ e))

include ha hab

/-- If the coCartesian edges of `a` are constant over `b`, then the fibres of `b` are coCartesian
fibrations with the coCartesian edges of `a`. -/
theorem isCoCartesianFibration_fibre (s : (NDelta.{u} 1) _⦋0⦌) :
    IsCoCartesianFibration ((fibre b s).ι ≫ a) ∧ ∀ e : (fibre b s : SSet.{u}) _⦋1⦌,
      IsCoCartesianEdge ((fibre b s).ι ≫ a) e ↔ IsCoCartesianEdge a e.1 := by
  have := quasicategory_nDelta_one.{u}
  have := ha.1
  have : Quasicategory X := quasicategory_of_innerFibration a
  have : InnerFibration b := innerFibration_of_quasicategory_nerve b
  have : Quasicategory (fibre b s : SSet.{u}) := quasicategory_fibre b s
  have : InnerFibration (lift b a) := innerFibration_lift (D := (DeltaN.{u} 1)ᵒᵖ) b a
  have hi : InnerFibration ((fibre b s).ι ≫ a) := innerFibration_of_quasicategory_nerve _
  have hc : ∀ e : (fibre b s : SSet.{u}) _⦋1⦌, IsCoCartesianEdge a e.1 →
      IsCoCartesianEdge ((fibre b s).ι ≫ a) e := fun e he =>
    IsCoCartesianEdge.of_isPullback (isPullback_fibre_lift b a s)
      ((isCoCartesianEdge_lift_iff_right (hab _ he)).2 he)
  have hl : ∀ (x : (fibre b s : SSet.{u}) _⦋0⦌) (f : (NDelta.{u} 1) _⦋1⦌),
      (NDelta.{u} 1).δ 1 f = ((fibre b s).ι ≫ a).app _ x →
        ∃ e : (fibre b s : SSet.{u}) _⦋1⦌, (fibre b s : SSet.{u}).δ 1 e = x ∧
          ((fibre b s).ι ≫ a).app _ e = f ∧ IsCoCartesianEdge a e.1 := fun x f hf => by
    obtain ⟨e, he₁, hef, he⟩ := ha.2 x.1 f hf
    have h : b.app _ e = (NDelta.{u} 1).σ 0 s := by
      rw [eq_σ_of_isInvertibleEdge (hab e he), ← δ_naturality_apply, he₁]
      exact congrArg _ ((vertex_mem_fibre_iff _ _ _).1 x.2)
    exact ⟨⟨e, mem_fibre_of_app_eq (SimplexCategory.σ 0) h⟩, Subtype.ext he₁, hef, he⟩
  refine ⟨⟨hi, fun x f hf => ?_⟩, fun e => ⟨fun he => ?_, hc e⟩⟩
  · obtain ⟨e, h₁, h₂, h₃⟩ := hl x f hf
    exact ⟨e, h₁, h₂, hc e h₃⟩
  · refine isCoCartesianEdge_map_of_exists_lift (F := (fibre b s).ι) hi ha.1 (fun x f hf => ?_) he
    obtain ⟨e, h₁, h₂, h₃⟩ := hl x f hf
    exact ⟨e, h₁, h₂, hc e h₃, h₃⟩

omit hab in
/-- **Transport between the fibres of `b`** is compatible with `a` and preserves its coCartesian
edges. -/
theorem comp_eq_of_isAssociatedFunctor
    (hba : ∀ e, IsCoCartesianEdge b e → (NDelta.{u} 1).IsInvertibleEdge (a.app _ e))
    {s t : (NDelta.{u} 1) _⦋0⦌} {φ : Edge s t} {R : (fibre b s : SSet.{u}) ⟶ fibre b t}
    (hR : IsAssociatedFunctor b φ R) :
    R ≫ (fibre b t).ι ≫ a = (fibre b s).ι ≫ a ∧
      ∀ e, IsCoCartesianEdge a e.1 → IsCoCartesianEdge a (R.app _ e).1 := by
  have := quasicategory_nDelta_one.{u}
  have := ha.1
  have : InnerFibration (lift a b) := innerFibration_lift (D := (DeltaN.{u} 1)ᵒᵖ) a b
  obtain ⟨η, ⟨hη, hηc⟩, h₀, h₁⟩ := hR
  have hinv := fun k => hba _ (hηc k)
  refine ⟨?_, fun e he => ?_⟩
  · have h := FurtherTheory.eq_fst_of_isInvertibleTransformation (H := η ≫ a) fun k => by
      have := CobordismGeneral.Localisation.isInvertibleEdge_mk' (hinv k)
      rwa [← yonedaEquiv_comp, Category.assoc] at this
    have h' := congrArg (ι₁ ≫ ·) h
    simpa only [ι₁_fst_assoc, reassoc_of% h₀, reassoc_of% h₁] using h'
  · have key : ∀ (v : (NDelta.{u} 1) _⦋0⦌) (x : (fibre b v : SSet.{u}) _⦋1⦌),
        (NDelta.{u} 1).IsInvertibleEdge (b.app _ x.1) := fun v x => by
      have h : b.app _ x.1 = (NDelta.{u} 1).σ 0 v :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp b v) (op ⦋1⦌)) x).trans
          (const_app_one v x)
      rw [h]
      exact ⟨(Edge.InvStruct.invStructId v).ofEq rfl⟩
    have h := isCoCartesianEdge_end (a := a) (b := b) hηc hinv (e := e) (by rw [h₀]; exact he)
      (by rw [h₀]; exact key _ e) (by rw [h₁]; exact key _ (R.app _ e))
    rw [h₁] at h
    exact h

end Fibres

end ComplementaryLemmas.InducedAction

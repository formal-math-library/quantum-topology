/-
The fibre over the class of a word.
-/
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.Congruence
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.Seam

/-!
# The fibre over the class of a word

Where the bordism of the value of a word is reached, every function of its components comes from
the components of its two ends, so every 2-cell over its class is the value shifted at the ends.
Shifts at a connected end are determined by the composite with the value.

## Main results

* `BordismPresentation.Signature.word_fibre_sameClass`: the field `word_fibre` of exactness.
* `BordismPresentation.Signature.IsSeamShift.componentSum_univ_right`, `…_left`: the total of a
  shift at an end is determined by the composite.
-/

open scoped CategoryTheory.Prod
open CategoryTheory Bicategory Set TopologicalSpace

noncomputable section

universe w v u₁ u

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

/-- Functions of components of a connected space are determined by their total. -/
theorem eq_of_componentSum_univ {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {s t : ConnectedComponents X →₀ ℤ} (h : componentSum s univ = componentSum t univ) :
    s = t := by
  classical
  refine Finsupp.ext fun c => ?_
  have hsub : Subsingleton (ConnectedComponents X) := ⟨fun a b => by
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
    exact ConnectedComponents.coe_eq_coe'.2
      (PreconnectedSpace.connectedComponent_eq_univ b ▸ mem_univ a)⟩
  have key : ∀ r : ConnectedComponents X →₀ ℤ, componentSum r univ = r c := fun r => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [componentSum, Finsupp.sum_eq_single (x : ConnectedComponents X)
      (fun b _ hb => (hb (Subsingleton.elim _ _)).elim) (fun _ => by simp)]
    simp
  rw [← key s, ← key t, h]

/-- Pushing keeps the sum over all components. -/
theorem componentSum_pushComponents_univ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {k : X → Y} (hk : Continuous k) (s : ConnectedComponents X →₀ ℤ) :
    componentSum (pushComponents hk s) univ = componentSum s univ := by
  rw [componentSum_pushComponents hk isClopen_univ, preimage_univ]

open scoped Manifold ContDiff in
/-- Shifts of one representative to representatives of one class have one sum over all
components. -/
theorem ShiftsBy.componentSum_univ_eq {A A' : Obj} {F G : CSig.Hom A A'} {x y y' : TwoHom F G}
    {ψ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y.bordism.carrier}
    {ψ' : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y'.bordism.carrier}
    {s s' : ConnectedComponents x.bordism.carrier →₀ ℤ} (h : ShiftsBy ψ s) (h' : ShiftsBy ψ' s')
    (he : TwoClass.mk y = TwoClass.mk y') : componentSum s univ = componentSum s' univ := by
  obtain ⟨φ, hφ⟩ := (isRelated_of_mk_eq_mk he).exists_shiftsBy
  obtain ⟨n, hn⟩ := x.bounding.exists_isSignature_restrictOpens finrank_closedModel ⊤ (by simp)
  have h₁ := ((h.trans hφ).2 ⊤ ⊤ (by simp) (by simp) (fun _ => Iff.rfl) n).1 hn
  have h₂ := (h'.2 ⊤ ⊤ (by simp) (by simp) (fun _ => Iff.rfl) n).1 hn
  have := y'.bounding.isSignature_restrictOpens_unique ⊤ (by simp) h₁ h₂
  simpa [boundingTrace, pushComponents] using this

variable {B : Bordism.ComponentwiseSignatureBordismBicategory}
  (hdet : ∀ A A', WeightsDetermine A A') (hloc : ∀ A A', GluingLocality A A')
  (hall : ∀ A A', HasAllShifts A A')
include hdet hloc hall

/-- Shifts at the target with one composite have one sum over all components. -/
theorem IsSeamShift.componentSum_univ_right {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b}
    {κ κ' : g ⟶ g} {η : f ⟶ g}
    {u u' : ConnectedComponents (B.hom g).bordism.carrier →₀ ℤ}
    (hκ : IsSeamShift (B.hom₂ κ) u) (hκ' : IsSeamShift (B.hom₂ κ') u') (he : η ≫ κ = η ≫ κ') :
    componentSum u univ = componentSum u' univ := by
  obtain ⟨x, hx⟩ := Quot.exists_rep (B.hom₂ η)
  obtain ⟨y, ψ, hψ⟩ := hall _ _ x (pushComponents (continuous_targetPoint x) u)
  obtain ⟨y', ψ', hψ'⟩ := hall _ _ x (pushComponents (continuous_targetPoint x) u')
  have := hψ.componentSum_univ_eq hψ' ((hκ.hom₂_comp_right hdet hloc hx hψ).symm.trans
    ((congrArg B.hom₂ he).trans (hκ'.hom₂_comp_right hdet hloc hx hψ')))
  simpa only [componentSum_pushComponents_univ] using this

/-- Shifts at the source with one composite have one sum over all components. -/
theorem IsSeamShift.componentSum_univ_left {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b}
    {κ κ' : f ⟶ f} {η : f ⟶ g}
    {u u' : ConnectedComponents (B.hom f).bordism.carrier →₀ ℤ}
    (hκ : IsSeamShift (B.hom₂ κ) u) (hκ' : IsSeamShift (B.hom₂ κ') u') (he : κ ≫ η = κ' ≫ η) :
    componentSum u univ = componentSum u' univ := by
  obtain ⟨x, hx⟩ := Quot.exists_rep (B.hom₂ η)
  obtain ⟨y, ψ, hψ⟩ := hall _ _ x (pushComponents (continuous_sourcePoint x) u)
  obtain ⟨y', ψ', hψ'⟩ := hall _ _ x (pushComponents (continuous_sourcePoint x) u')
  have := hψ.componentSum_univ_eq hψ' ((hκ.hom₂_comp_left hdet hloc hx hψ).symm.trans
    ((congrArg B.hom₂ he).trans (hκ'.hom₂_comp_left hdet hloc hx hψ')))
  simpa only [componentSum_pushComponents_univ] using this

variable {P : SymmetricMonoidalPresentation.{u}} {ψ : P.Model B.toSymMonBicat}
  {N : SymMonBicat.{w, v, u₁}} {φ : P.Model N} {π : ModelComparison φ ψ}
  {L : ∀ x : P.gen₀, Set (𝟙 (φ.obj x) ⟶ 𝟙 (φ.obj x))}

/-- **Every cell over the class of a word is a shift of its value**, where the classes of the
generators are reached. -/
theorem word_fibre_sameClass (hφ : IsParagraphFull φ) (hreal : RealisesShifts π L)
    (hgen : ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄
      (e : P.gen₂ f g), ∀ X, TwoBordism.Class.mk X =
        (B.hom₂ (ψ.paragraph (.single (.word (.gen e))))).bordismClass → IsReached X)
    ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄
    (e : BinaryWord₂ P.gen₂ f g) (γ : ψ.sentence f ⟶ ψ.sentence g)
    (hγ : SameClass ψ (ψ.paragraph (.single (.word e))) γ) :
    ∃ v ∈ atomShifts φ L (.word e), π.map v = γ := by
  obtain ⟨x, hx⟩ := Quot.exists_rep (B.hom₂ (ψ.paragraph (.single (.word e))))
  obtain ⟨y, hy⟩ := Quot.exists_rep (B.hom₂ γ)
  have hr : IsReached x.bordism := by
    cases e with
    | gen e => exact hgen e _ (congrArg TwoClass.bordismClass hx)
    | sym s =>
      have : IsIso (ψ.paragraph (.single (.word (.sym s)))) :=
        inferInstanceAs (IsIso (B.toSymMonBicat.evalSymbol₂ ψ.obj ψ.hom s).hom)
      exact isReached_of_isIso _ _ (congrArg TwoClass.bordismClass hx)
    | symInv s =>
      have : IsIso (ψ.paragraph (.single (.word (.symInv s)))) :=
        inferInstanceAs (IsIso (B.toSymMonBicat.evalSymbol₂ ψ.obj ψ.hom s).inv)
      exact isReached_of_isIso _ _ (congrArg TwoClass.bordismClass hx)
  obtain ⟨χ, hχ⟩ := TwoBordism.Class.mk_eq_mk_iff.1 (show TwoBordism.Class.mk x.bordism =
    TwoBordism.Class.mk y.bordism from (congrArg TwoClass.bordismClass hx).trans
      (hγ.trans (congrArg TwoClass.bordismClass hy).symm))
  obtain ⟨s, hs⟩ := exists_shiftsBy x y χ hχ
  -- the function comes from the two ends
  obtain ⟨u, v, huv⟩ : ∃ u v, pushComponents (continuous_sourcePoint x) u +
      pushComponents (continuous_targetPoint x) v = s := by
    clear hs
    induction s using Finsupp.induction_linear with
    | zero => exact ⟨0, 0, by simp [pushComponents]⟩
    | add s t hs ht =>
      obtain ⟨u, v, rfl⟩ := hs
      obtain ⟨u', v', rfl⟩ := ht
      exact ⟨u + u', v + v', by simp only [pushComponents, Finsupp.mapDomain_add]; abel⟩
    | single c n =>
      obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨q, hq, hqp⟩ := (TwoBordism.isReached_iff _).1 hr p
      rcases hq with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · refine ⟨Finsupp.single (_root_.ConnectedComponents.mk q) n, 0, ?_⟩
        simp only [pushComponents, Finsupp.mapDomain_single, Finsupp.mapDomain_zero, add_zero]
        exact congrArg (Finsupp.single · n) (ConnectedComponents.coe_eq_coe'.2 hqp)
      · refine ⟨0, Finsupp.single (_root_.ConnectedComponents.mk q) n, ?_⟩
        simp only [pushComponents, Finsupp.mapDomain_single, Finsupp.mapDomain_zero, zero_add]
        exact congrArg (Finsupp.single · n) (ConnectedComponents.coe_eq_coe'.2 hqp)
  obtain ⟨K, hK, hKu⟩ := hreal f u
  obtain ⟨K', hK', hKv⟩ := hreal g v
  refine ⟨K ≫ φ.paragraph (.single (.word e)) ≫ K', by
    rw [atomShifts]; exact ⟨K, hK, K', hK', rfl⟩, ?_⟩
  rw [π.map_comp hφ, π.map_comp hφ, π.map_paragraph]
  obtain ⟨x', σ, hσ⟩ := hall _ _ x (pushComponents (continuous_targetPoint x) v)
  obtain ⟨x'', τ, hτ⟩ := hall _ _ x' (pushComponents (continuous_sourcePoint x') u)
  refine B.hom₂.injective ((hKu.hom₂_comp_left hdet hloc
    (hKv.hom₂_comp_right hdet hloc hx hσ).symm hτ).trans ?_)
  refine ((hσ.trans hτ).mk_eq_mk (hdet _ _) hs fun U _ => ?_).trans hy
  congr 1
  rw [← huv, pushComponents_comp, add_comm]
  congr 1
  refine pushComponents_congr _ _ (fun p => ?_) u
  show σ.symm (sourcePoint x' p) ∈ connectedComponent (sourcePoint x p)
  rw [← hσ.1.apply_endPoints.1 p, σ.symm_apply_apply]
  exact mem_connectedComponent

end BordismPresentation.Signature

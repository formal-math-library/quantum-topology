import Canon.Lemmas.InfinityCat.CoCartesianUlift
import Canon.Lemmas.InfinityCat.NFinOperad

/-!
# ∞-operads in a larger universe

The lift of an ∞-operad to a larger universe is an ∞-operad.

## Main results

* `ComplementaryLemmas.UniverseLift.finPointedIso`: the nerve of pointed finite sets in a larger universe.
* `ComplementaryLemmas.UniverseLift.isInfinityOperad`: the lift of an ∞-operad is an ∞-operad.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas.UniverseLift

variable {O S : SSet.{0}} {p : O ⟶ S} {S' : SSet.{u}} (j : SSet.uliftFunctor.{u, 0}.obj S ≅ S')

/-- The lift of a map with a lifting property has it against the lifted maps. -/
theorem hasLiftingProperty {A B : SSet.{0}} {i : A ⟶ B} {A' B' : SSet.{u}} {i' : A' ⟶ B'}
    (e : Arrow.mk (SSet.uliftFunctor.{u, 0}.map i) ≅ Arrow.mk i') (h : HasLiftingProperty i p) :
    HasLiftingProperty i' (SSet.uliftFunctor.{u, 0}.map p ≫ j.hom) := by
  let ff := SSet.Ulift.fullyFaithful.{u, 0}
  have w : e.hom.left ≫ i' = SSet.uliftFunctor.{u, 0}.map i ≫ e.hom.right := Arrow.w e.hom
  have w' : e.inv.left ≫ SSet.uliftFunctor.{u, 0}.map i = i' ≫ e.inv.right := Arrow.w e.inv
  refine ⟨fun {f g} sq => ?_⟩
  have sq' : CommSq (ff.preimage (e.hom.left ≫ f)) i p
      (ff.preimage (e.hom.right ≫ g ≫ j.inv)) := by
    refine ⟨ff.map_injective ?_⟩
    have := sq.w
    simp only [Functor.map_comp, ff.map_preimage, Category.assoc]
    rw [← reassoc_of% w, ← reassoc_of% this]
    simp
  obtain ⟨⟨l, h₁, h₂⟩⟩ := (h.sq_hasLift sq').exists_lift
  refine ⟨⟨⟨e.inv.right ≫ SSet.uliftFunctor.{u, 0}.map l, ?_, ?_⟩⟩⟩
  · have := congrArg (SSet.uliftFunctor.{u, 0}.map ·) h₁
    simp only [Functor.map_comp, ff.map_preimage] at this
    rw [← reassoc_of% w', this]
    simp
  · have := congrArg (SSet.uliftFunctor.{u, 0}.map ·) h₂
    simp only [Functor.map_comp, ff.map_preimage] at this
    rw [Category.assoc, reassoc_of% this]
    simp

/-- The lift of an inner fibration is an inner fibration. -/
theorem innerFibrations_map (h : innerFibrations p) :
    innerFibrations (SSet.uliftFunctor.{u, 0}.map p ≫ j.hom) := by
  rintro _ _ _ ⟨i, h₀, hn⟩
  exact hasLiftingProperty j (SSet.Ulift.hornArrowIso.{u, 0} _) (h _ ⟨i, h₀, hn⟩)

/-- An edge is coCartesian exactly when its lift to a larger universe is. -/
theorem isCocartesianEdge_iff (e : O _⦋1⦌) :
    SSet.IsCocartesianEdge (SSet.uliftFunctor.{u, 0}.map p ≫ j.hom) (ULift.up e) ↔
      SSet.IsCocartesianEdge p e := by
  let ff := SSet.Ulift.fullyFaithful.{u, 0}
  constructor
  · intro h n σ τ hσ sq
    let H := SSet.Ulift.hornArrowIso.{u, 0} (0 : Fin (n + 3))
    have w : H.hom.left ≫ Λ[n + 2, 0].ι =
        SSet.uliftFunctor.{u, 0}.map Λ[n + 2, 0].ι ≫ H.hom.right := Arrow.w H.hom
    have w' : H.inv.left ≫ SSet.uliftFunctor.{u, 0}.map Λ[n + 2, 0].ι =
        Λ[n + 2, 0].ι ≫ H.inv.right := Arrow.w H.inv
    have hsq := congrArg (SSet.uliftFunctor.{u, 0}.map ·) sq.w
    simp only [Functor.map_comp] at hsq
    obtain ⟨⟨l, h₁, h₂⟩⟩ := (h n (H.inv.left ≫ SSet.uliftFunctor.{u, 0}.map σ)
      (H.inv.right ≫ SSet.uliftFunctor.{u, 0}.map τ ≫ j.hom) (congrArg ULift.up hσ)
      ⟨by rw [Category.assoc, reassoc_of% hsq, reassoc_of% w']⟩).exists_lift
    refine ⟨⟨⟨ff.preimage (H.hom.right ≫ l), ff.map_injective ?_, ff.map_injective ?_⟩⟩⟩
    · simp only [Functor.map_comp, ff.map_preimage]
      rw [← reassoc_of% w, h₁]
      simp
    · simp only [Functor.map_comp, ff.map_preimage]
      rw [← cancel_mono j.hom, Category.assoc, Category.assoc, h₂]
      simp
  · intro he
    exact isCocartesianEdge_of_iso (O₁ := SSet.uliftFunctor.{u, 0}.obj O) (Iso.refl _) (Iso.refl _)
      (by simp) (isCoCartesianEdge_uliftFunctor j
        (isCoCartesianEdge_of_iso (q := p) (p := p) (Iso.refl _) (Iso.refl _) (by simp) he))

/-- A relative product stays one in a larger universe. -/
theorem isDiscreteRelativeLimit {x : O _⦋0⦌} {n : ℕ} {e : Fin n → O _⦋1⦌}
    (h : SSet.IsDiscreteRelativeLimit p x e) :
    SSet.IsDiscreteRelativeLimit (SSet.uliftFunctor.{u, 0}.map p ≫ j.hom) (ULift.up x)
      fun i => ULift.up (e i) := by
  intro k ω₀ σ τ₀ τ h1 h2 h3 h4 h5 h6
  let ff := SSet.Ulift.fullyFaithful.{u, 0}
  let B := SSet.Ulift.boundaryArrowIso.{u, 0} (k + 1)
  let H := SSet.Ulift.hornArrowIso.{u, 0} (Fin.last (k + 2))
  have wB : B.hom.left ≫ ∂Δ[k + 1].ι =
      SSet.uliftFunctor.{u, 0}.map ∂Δ[k + 1].ι ≫ B.hom.right := Arrow.w B.hom
  have wB' : B.inv.left ≫ SSet.uliftFunctor.{u, 0}.map ∂Δ[k + 1].ι =
      ∂Δ[k + 1].ι ≫ B.inv.right := Arrow.w B.inv
  have wH : H.hom.left ≫ Λ[k + 2, Fin.last (k + 2)].ι =
      SSet.uliftFunctor.{u, 0}.map Λ[k + 2, Fin.last (k + 2)].ι ≫ H.hom.right := Arrow.w H.hom
  have wH' : H.inv.left ≫ SSet.uliftFunctor.{u, 0}.map Λ[k + 2, Fin.last (k + 2)].ι =
      Λ[k + 2, Fin.last (k + 2)].ι ≫ H.inv.right := Arrow.w H.inv
  have wδ : SSet.uliftFunctor.{u, 0}.map (stdSimplex.δ (Fin.last (k + 2))) ≫ H.hom.right =
      B.hom.right ≫ stdSimplex.δ (Fin.last (k + 2)) := rfl
  have wδ' : B.inv.right ≫ SSet.uliftFunctor.{u, 0}.map (stdSimplex.δ (Fin.last (k + 2))) =
      stdSimplex.δ (Fin.last (k + 2)) ≫ H.inv.right := rfl
  obtain ⟨ω, hω₁, hω₂, hω₃⟩ := h k (ff.preimage (B.hom.left ≫ ω₀))
    (fun i => ff.preimage (H.hom.left ≫ σ i)) (ff.preimage (B.hom.right ≫ τ₀ ≫ j.inv))
    (fun i => ff.preimage (H.hom.right ≫ τ i ≫ j.inv))
    (fun v hv => congrArg ULift.down (h1 (B.hom.left.app _ ⟨v⟩) (by
      obtain ⟨v, hv'⟩ := v
      obtain rfl : v = _ := hv
      rfl)))
    (fun i => congrArg ULift.down (h2 i))
    (fun i m s t hst => congrArg ULift.down (h3 i m (B.hom.left.app _ ⟨s⟩) (H.hom.left.app _ ⟨t⟩)
      (congrArg (fun z => H.hom.right.app _ (ULift.up z)) hst)))
    (ff.map_injective (by
      simp only [Functor.map_comp, ff.map_preimage, Category.assoc]
      rw [← reassoc_of% wB, reassoc_of% h4]
      simp))
    (fun i => ff.map_injective (by
      simp only [Functor.map_comp, ff.map_preimage, Category.assoc]
      rw [← reassoc_of% wH, reassoc_of% h5 i]
      simp))
    (fun i => ff.map_injective (by
      simp only [Functor.map_comp, ff.map_preimage]
      rw [reassoc_of% wδ, reassoc_of% h6 i]))
  have g₁ := congrArg (SSet.uliftFunctor.{u, 0}.map ·) hω₁
  have g₂ := congrArg (SSet.uliftFunctor.{u, 0}.map ·) hω₂
  simp only [Functor.map_comp, ff.map_preimage] at g₁ g₂
  refine ⟨B.inv.right ≫ SSet.uliftFunctor.{u, 0}.map ω, ?_, ?_, fun i => ?_⟩
  · rw [← reassoc_of% wB', g₁]
    simp
  · rw [Category.assoc, reassoc_of% g₂]
    simp
  · obtain ⟨ω', h₁, h₂, h₃⟩ := hω₃ i
    have g₁ := congrArg (SSet.uliftFunctor.{u, 0}.map ·) h₁
    have g₂ := congrArg (SSet.uliftFunctor.{u, 0}.map ·) h₂
    have g₃ := congrArg (SSet.uliftFunctor.{u, 0}.map ·) h₃
    simp only [Functor.map_comp, ff.map_preimage] at g₁ g₂ g₃
    refine ⟨H.inv.right ≫ SSet.uliftFunctor.{u, 0}.map ω', ?_, ?_, ?_⟩
    · rw [← reassoc_of% wH', g₁]
      simp
    · rw [Category.assoc, reassoc_of% g₂]
      simp
    · rw [← reassoc_of% wδ', g₃]

/-- The nerve of pointed finite sets in a larger universe is the lift of that in the universe
`0`. -/
def finPointedIso : SSet.uliftFunctor.{u, 0}.obj finPointedNerve.{0} ≅ finPointedNerve.{u} :=
  NatIso.ofComponents fun _ ↦ Equiv.toIso
    { toFun x := ULift.up x.down.down
      invFun y := ULift.up (ULift.up y.down)
      left_inv _ := rfl
      right_inv _ := rfl }

/-- **An ∞-operad in a larger universe**: the lift of an ∞-operad is an ∞-operad. -/
theorem isInfinityOperad {p : O ⟶ finPointedNerve.{0}} (h : SSet.IsInfinityOperad p) :
    SSet.IsInfinityOperad (SSet.uliftFunctor.{u, 0}.map p ≫ finPointedIso.hom) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨innerFibrations_map _ h₁, fun x g hg hx => ?_, fun n x e hx he => ?_, fun n c hc => ?_⟩
  · obtain ⟨e, he₁, he₂, he₃⟩ := h₂ x.down (finPointedIso.inv.app _ g).down hg
      (congrArg (fun z => (finPointedIso.inv.app _ z).down) hx :)
    exact ⟨ULift.up e, congrArg ULift.up he₁,
      congrArg (fun z => finPointedIso.hom.app _ (ULift.up z)) he₂,
      (isCocartesianEdge_iff _ e).2 he₃⟩
  · exact isDiscreteRelativeLimit _ (h₃ n x.down (fun i => (e i).down)
      (congrArg (fun z => (finPointedIso.inv.app _ z).down) hx :) fun i =>
        ⟨congrArg ULift.down (he i).1,
          (congrArg (fun z => (finPointedIso.inv.app _ z).down) (he i).2.1 :),
          (isCocartesianEdge_iff _ _).1 (he i).2.2⟩)
  · obtain ⟨x, e, hx, he⟩ := h₄ n (fun i => (c i).down)
      fun i => (congrArg (fun z => (finPointedIso.inv.app _ z).down) (hc i) :)
    exact ⟨ULift.up x, fun i => ULift.up (e i),
      congrArg (fun z => finPointedIso.hom.app _ (ULift.up z)) hx, fun i =>
        ⟨congrArg ULift.up (he i).1, congrArg ULift.up (he i).2.1,
          congrArg (fun z => finPointedIso.hom.app _ (ULift.up z)) (he i).2.2.1,
          (isCocartesianEdge_iff _ _).2 (he i).2.2.2⟩⟩

end ComplementaryLemmas.UniverseLift

end

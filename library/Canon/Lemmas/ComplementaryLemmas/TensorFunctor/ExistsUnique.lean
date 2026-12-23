import Canon.AlgebraicTopology.Quasicategory.Operad.FunctionOperad
import Canon.Lemmas.ComplementaryLemmas.TensorFunctor.FibreProduct
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Existence and uniqueness of tensor functors

In an `O`-monoidal ∞-category every operation `φ` of the ∞-operad `O` has a tensor functor, from the
product of the fibres over its sources to the fibre over its target, and any two of them are
naturally equivalent (Lurie, *Higher algebra*, Remark 2.1.2.16).  Indeed, the functors of the inert
edges identify the fibre over the list of the sources with the product of the fibres over its
members.

## Main results

* `ComplementaryLemmas.TensorFunctor.isEquivalence_pi_lift`: the fibre over a list of objects.
* `ComplementaryLemmas.TensorFunctor.exists_isMultimorphismTensorFunctor`: existence.
* `ComplementaryLemmas.TensorFunctor.areEquivalentFunctors_of_isMultimorphismTensorFunctor`: uniqueness.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat FurtherTheory.InertLifts

noncomputable section

namespace ComplementaryLemmas.TensorFunctor

/-- Functors to an ∞-category are equivalent when a homotopy with invertible components joins
them. -/
theorem areEquivalentFunctors_iff {A Z : SSet.{u}} [Quasicategory Z] {F G : A ⟶ Z} :
    AreEquivalentFunctors F G ↔ AreNaturallyEquivalent F G :=
  areNaturallyEquivalent_iff_nonempty_iso.symm

variable {C O : SSet.{u}} {pO : O ⟶ finPointedNerve.{u}} {p : C ⟶ O} {x y : O _⦋0⦌}

/-! ### Functors between the fibres -/

/-- The fibre as a simplicial subset and as a pullback. -/
def fibreIso (p : C ⟶ O) (s : O _⦋0⦌) : (fibre p s : SSet.{u}) ≅ fiber p s where
  hom := pullback.lift (fibre p s).ι (stdSimplex.isTerminalObj₀.from _)
    (by rw [fibre_ι_comp, comp_const])
  inv := Subcomplex.lift (pullback.fst _ _)
    (range_le_fibre p s _ (by rw [pullback.condition, comp_const]))
  hom_inv_id := by
    rw [← cancel_mono (fibre p s).ι, Category.assoc, Subcomplex.lift_ι, pullback.lift_fst,
      Category.id_comp]
  inv_hom_id := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, Subcomplex.lift_ι, Category.id_comp]

theorem fibreIso_hom_fst (s : O _⦋0⦌) :
    (fibreIso p s).hom ≫ pullback.fst _ _ = (fibre p s).ι :=
  pullback.lift_fst _ _ _

theorem fibreIso_inv_ι (s : O _⦋0⦌) : (fibreIso p s).inv ≫ (fibre p s).ι = pullback.fst _ _ :=
  Subcomplex.lift_ι _ (range_le_fibre p s _ (by rw [pullback.condition, comp_const]))

/-- The fibres of an inner fibration are ∞-categories. -/
theorem quasicategory_fiber [InnerFibration p] (s : O _⦋0⦌) : Quasicategory (fiber p s) :=
  quasicategory_of_iso (fibreIso p s)

/-- The two notions of a functor between fibres that an edge induces agree. -/
theorem isFibreTransport_iff {g : Edge x y} {T : fiber p x ⟶ fiber p y} :
    IsFibreTransport p g.edge T ↔
      IsAssociatedFunctor p g ((fibreIso p x).hom ≫ T ≫ (fibreIso p y).inv) := by
  constructor
  · rintro ⟨H, h₀, h₁, hp, hc⟩
    refine ⟨(fibreIso p x).hom ▷ Δ[1] ≫ H, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
    · rw [Category.assoc, hp, whiskerRight_snd_assoc]
    · have := (isCocartesianEdge_iff _ _).1 (hc ((fibreIso p x).hom.app _ k))
      rwa [← const_comp, ← Category.id_comp (𝟙 Δ[1]), ← lift_whiskerRight_assoc] at this
    · rw [ι₀_comp_assoc]
      exact (congrArg _ h₀).trans (fibreIso_hom_fst x)
    · rw [ι₁_comp_assoc, Category.assoc, Category.assoc, fibreIso_inv_ι]
      exact congrArg _ h₁
  · rintro ⟨H, ⟨hp, hc⟩, h₀, h₁⟩
    refine ⟨(fibreIso p x).inv ▷ Δ[1] ≫ H, ?_, ?_, ?_, fun k => (isCocartesianEdge_iff _ _).2 ?_⟩
    · refine (ι₀_comp_assoc _ _).trans ?_
      rw [h₀, fibreIso_inv_ι]
    · refine (ι₁_comp_assoc _ _).trans ?_
      rw [h₁, Category.assoc, Category.assoc, fibreIso_inv_ι, Iso.inv_hom_id_assoc]
    · rw [Category.assoc, hp, whiskerRight_snd_assoc]
    · have := hc ((fibreIso p x).inv.app _ k)
      rwa [← const_comp, ← Category.id_comp (𝟙 Δ[1]), ← lift_whiskerRight_assoc] at this

/-- Every edge of the base induces a functor between the fibres over its ends. -/
theorem exists_isFibreTransport (hp : IsCoCartesianFibration p) (g : Edge x y) :
    ∃ T, IsFibreTransport p g.edge (x := x) (y := y) T := by
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp g
  refine ⟨(fibreIso p x).inv ≫ F ≫ (fibreIso p y).hom, isFibreTransport_iff.2 ?_⟩
  rwa [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

/-- The functor that an edge of the base induces is unique up to natural equivalence. -/
theorem areNaturallyEquivalent_of_isFibreTransport (hp : IsCoCartesianFibration p) {g : Edge x y}
    {T T' : fiber p x ⟶ fiber p y} (hT : IsFibreTransport p g.edge T)
    (hT' : IsFibreTransport p g.edge T') : AreNaturallyEquivalent T T' := by
  have h := (((isFibreTransport_iff.1 hT).areNaturallyEquivalent hp rfl
    (isFibreTransport_iff.1 hT')).comp_left (fibreIso p x).inv).comp_right (fibreIso p y).hom
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc] using h

/-! ### Tensor functors -/

variable {n : ℕ} {X : Fin n → O _⦋0⦌} {ρ : Fin n → O _⦋1⦌} (h : IsOMonoidal pO p)

include h

section

variable (hx : pO.app _ x = finStarVertex n) (hρ : ∀ i, IsInertOver pO (ρ i) ∧
    O.δ 1 (ρ i) = x ∧ O.δ 0 (ρ i) = X i ∧ pO.app _ (ρ i) = finStarEdge (FinPointed.proj n i))

include hx hρ

/-- **The fibre over a list is the product of the fibres over its members**, by the functors of the
edges `ρ i`. -/
theorem isEquivalence_pi_lift (T : ∀ i, fiber p x ⟶ fiber p (X i))
    (hT : ∀ i, IsFibreTransport p (ρ i) (T i)) : IsEquivalence (Pi.lift T) := by
  obtain ⟨F, hF, hE⟩ := exists_isEquivalence_pi_lift h hx hρ
  have hE' : IsEquivalence (Pi.lift fun i => (fibreIso p x).hom ≫ T i ≫ (fibreIso p (X i)).inv) :=
    hE.of_areNaturallyEquivalent (AreNaturallyEquivalent.pi_lift fun i =>
      (hF i).areNaturallyEquivalent (isCoCartesianFibration h) rfl
        ((isFibreTransport_iff (g := leg hρ i)).1 (hT i)))
  have := hE'.1
  have := hE'.2.1
  have := quasicategory_of_iso (fibreIso p x)
  have e : Pi.lift T = (fibreIso p x).inv ≫ (Pi.lift fun i => (fibreIso p x).hom ≫ T i ≫
      (fibreIso p (X i)).inv) ≫ Limits.Pi.map fun i => (fibreIso p (X i)).hom := by
    refine Pi.hom_ext _ _ fun i => ?_
    rw [Pi.lift_π, Category.assoc, Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  exact e ▸ (isEquivalence_of_isIso _).comp (hE'.comp (isEquivalence_of_isIso _))

/-- **Every operation has a tensor functor.** -/
theorem exists_isMultimorphismTensorFunctor {φ : O _⦋1⦌} (hφ : IsMultimorphism pO φ)
    (hφx : O.δ 1 φ = x) (hφy : O.δ 0 φ = y) :
    ∃ F, IsMultimorphismTensorFunctor pO p x (y := y) X ρ φ F := by
  have hp := isCoCartesianFibration h
  choose T hT using fun i => exists_isFibreTransport hp (leg hρ i)
  obtain ⟨G, hG⟩ := exists_isFibreTransport hp (Edge.mk φ hφx hφy)
  obtain ⟨_, hX, s, -, hs⟩ := isEquivalence_pi_lift h hx hρ T hT
  refine ⟨s ≫ G, hx, hρ, hφx, hφy, s, G, fun i => ⟨T i, hT i, ?_⟩, ⟨hφ, hG⟩, ⟨Iso.refl _⟩⟩
  have := hp.1
  have := quasicategory_fiber (p := p) (X i)
  refine areEquivalentFunctors_iff.2 ?_
  have h' := hs.comp_right (Pi.π (fun i => fiber p (X i)) i)
  rwa [Category.assoc, Pi.lift_π, Category.id_comp] at h'

end

/-- **The tensor functor of an operation is unique** up to natural equivalence. -/
theorem areEquivalentFunctors_of_isMultimorphismTensorFunctor {φ : O _⦋1⦌}
    {F F' : (∏ᶜ fun i => fiber p (X i)) ⟶ fiber p y}
    (hF : IsMultimorphismTensorFunctor pO p x X ρ φ F)
    (hF' : IsMultimorphismTensorFunctor pO p x X ρ φ F') : AreEquivalentFunctors F F' := by
  obtain ⟨hx, hρ, hφx, hφy, s, G, hs, hG, hFG⟩ := hF
  obtain ⟨-, -, -, -, s', G', hs', hG', hFG'⟩ := hF'
  choose T hT hsT using hs
  choose T' hT' hsT' using hs'
  have hp := isCoCartesianFibration h
  have := hp.1
  have (s : O _⦋0⦌) := quasicategory_fiber (p := p) s
  simp only [areEquivalentFunctors_iff] at hsT hsT' hFG hFG' ⊢
  have e (r : (∏ᶜ fun i => fiber p (X i)) ⟶ fiber p x) :
      (Pi.lift fun i => r ≫ T i) = r ≫ Pi.lift T :=
    Pi.hom_ext _ _ fun i => by rw [Pi.lift_π, Category.assoc, Pi.lift_π]
  obtain ⟨_, hX, r, hr, -⟩ := isEquivalence_pi_lift h hx hρ T hT
  have hT'T (i) := areNaturallyEquivalent_of_isFibreTransport hp (g := leg hρ i) (hT' i) (hT i)
  have hsT'' : AreNaturallyEquivalent (s ≫ Pi.lift T) (s' ≫ Pi.lift T) := by
    rw [← e, ← e]
    exact .pi_lift fun i => ((hsT i).trans (hsT' i).symm).trans ((hT'T i).comp_left s')
  have hss : AreNaturallyEquivalent s s' := by
    have h₁ := (hr.comp_left s).trans ((hsT''.comp_right r).trans (hr.comp_left s').symm)
    rwa [Category.comp_id, Category.comp_id] at h₁
  exact (hFG.trans (hss.comp_right G)).trans (((areNaturallyEquivalent_of_isFibreTransport hp
    (g := Edge.mk φ hφx hφy) hG.2 hG'.2).comp_left s').trans hFG'.symm)

end ComplementaryLemmas.TensorFunctor

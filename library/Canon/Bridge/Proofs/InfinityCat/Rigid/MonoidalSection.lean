import Canon.Bridge.Proofs.InfinityCat.FibrewiseInd.StraightenedFamily
import Canon.Bridge.Proofs.InfinityCat.Rigid.MonoidalSection.Operations
import Canon.Bridge.Proofs.InfinityCat.Rigid.OperatorDiagrams
import Canon.Lemmas.InfinityCat.CatInftyTimes.AlgebraDiagram

/-!
# A presentably symmetric monoidal infinity-category as a section of the nerve of operators

Let `A` be presentably symmetric monoidal and `F₀` a diagram that gives the transports of `A`.
Replace the value at `{*, 1, …, n}` by the power of the underlying infinity-category along the
Segal equivalence.  The edges then become operators, so the new diagram is the image of a section
of the nerve of operators over pointed finite sets all of whose families consist of copies of the
underlying infinity-category.  Its edges over inert maps are projections, so coCartesian.

See more: Lurie, *Higher algebra*, Proposition 2.4.1.7 and Remark 4.8.1.9.

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.exists_operators_section`: the section.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

namespace SymmetricMonoidalInfinityCategory

variable (A : SymmetricMonoidalInfinityCategory.{u})

/-- **The section of the nerve of operators.**  A diagram that gives the transports of a
presentably symmetric monoidal infinity-category is naturally equivalent to the products of a
section of the nerve of operators with copies of the underlying infinity-category as members,
which takes edges over inert maps to coCartesian edges. -/
theorem exists_operators_section (hA : A.IsPresentablySymmetricMonoidal.{w})
    (F₀ : SSet.uliftFunctor.{u + 1, u}.obj NFin.{u} ⟶ CatInfty.{u})
    (α : ∀ s : NFin.{u} _⦋0⦌,
      (CatInfty.obj (F₀.app _ (ULift.up s))).obj ⟶ (fibre A.proj s : SSet.{u}))
    (hα : ∀ s, IsEquivalence (α s))
    (hnat : ∀ (s t : NFin.{u} _⦋0⦌) (a : Edge s t)
      (P : (fibre A.proj s : SSet.{u}) ⟶ fibre A.proj t), IsAssociatedFunctor A.proj a P →
        NatEquiv (α s ≫ P) ((CatInfty.functor ((liftedEdge a).map F₀)).hom ≫ α t)) :
    ∃ s : SSet.uliftFunctor.{u + 1, u}.obj NFin.{u} ⟶
        SimplicialNerve ProductOperators.{w, u},
      s ≫ ProductOperators.proj = NFin.ofULift ∧
        (∀ k : NFin.{u} _⦋0⦌, s.app _ (ULift.up k) = ProductOperators.object
          (A.powerFamily hA (nerveEquiv k).card)) ∧
        (∀ e, NFin.IsInertEdge (NFin.ofULift.{u}.app _ e) →
          IsCoCartesianEdge ProductOperators.proj.{w, u} (s.app (op ⦋1⦌) e)) ∧
        NatEquiv (s ≫ ProductOperators.forget) F₀ := by
  have hc := A.isSymmetricMonoidal.isCoCartesianFibration
  have := hc.1
  have hNFin : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := Straightening.quasicategory_catInfty.{u}
  have : ∀ v, Quasicategory (fibre A.proj v : SSet.{u}) := fun _ => quasicategory_fibre _ _
  have : ∀ v : CatInfty.{u} _⦋0⦌, Quasicategory (CatInfty.obj v).obj := fun v =>
    (CatInfty.obj v).property
  have : InnerFibration (Y := nerve FinPtd.{u}) A.proj := hc.1
  have : ∀ l, Quasicategory
      (fibre (S := nerve FinPtd.{u}) A.proj (nerveEquiv.symm (FinPtd.of.{u} l)) : SSet.{u}) :=
    fun _ => quasicategory_fibre _ _
  obtain ⟨E, hE, hop, hinert⟩ := A.exists_segal_operations hA
  let card : NFin.{u} _⦋0⦌ → ℕ := fun k => (nerveEquiv k).card
  let P : ℕ → CatObj.{u} := fun n =>
    CatFamily.productObj (PresentableFamily.toCatFamily (A.powerFamily hA n))
  have hpt : ∀ k : NFin.{u} _⦋0⦌, k = NFin.pt (card k) :=
    fun k => (nerveEquiv.symm_apply_apply k).symm
  let E' : ∀ k, (fibre A.proj k : SSet.{u}) ⟶ (P (card k)).carrier := fun k =>
    eqToHom (congrArg (fun v => (fibre A.proj v : SSet.{u})) (hpt k)) ≫ E (card k)
  have hE' : ∀ n, E' (NFin.pt n) = E n := fun n => Category.id_comp (E n)
  have hψ : ∀ k, IsEquivalence (α k ≫ E' k) := fun k => by
    obtain ⟨n, rfl⟩ : ∃ n, k = NFin.pt n := ⟨_, hpt k⟩
    rw [hE']
    exact (hα _).comp (hE n)
  let L : SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}.obj NFin.{u}
  have hedge : ∀ {n m : ℕ} (e : Edge (X := L) (ULift.up (NFin.pt.{u} n)) (ULift.up (NFin.pt m))),
      ∃ g : FinPtd.of.{u} n ⟶ FinPtd.of m,
        e = liftedEdge (nerve.edgeMk g : Edge (NFin.pt.{u} n) (NFin.pt m)) := fun {n m} e => by
    let a₀ : Edge (NFin.pt.{u} n) (NFin.pt m) :=
      Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)
    refine ⟨nerve.homEquiv a₀, ?_⟩
    refine Edge.ext ?_
    exact (congrArg (fun z : Edge (NFin.pt.{u} n) (NFin.pt m) => ULift.up z.edge)
      (nerve.homEquiv.symm_apply_apply a₀)).symm
  have hmk : ∀ {n m : ℕ} (g : FinPtd.of.{u} n ⟶ FinPtd.of m),
      NFin.ofULift.app (op ⦋1⦌) (liftedEdge (nerve.edgeMk g : Edge (NFin.pt.{u} n)
        (NFin.pt m))).edge =
        ComposableArrows.mk₁ (show FinPtd.of.{u + 1} n ⟶ FinPtd.of m from g) := fun g => by
    refine ComposableArrows.ext₁ rfl rfl ?_
    change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  let ψ : ∀ k : L _⦋0⦌, (CatInfty.obj (F₀.app _ k)).obj ⟶ (P (card k.down)).carrier :=
    fun k => α k.down ≫ E' k.down
  have key : ∀ {n m : ℕ} (g : FinPtd.of.{u} n ⟶ FinPtd.of m)
      (F : (fibre A.proj (NFin.pt n) : SSet.{u}) ⟶ fibre A.proj (NFin.pt m)),
      IsAssociatedFunctor A.proj (nerve.edgeMk g) F →
      ∀ o : PresentableFamily.toCatFamily (A.powerFamily hA n) ⟶
          PresentableFamily.toCatFamily (A.powerFamily hA m),
        AreNaturallyEquivalent (F ≫ E m) (E n ≫ CatFamily.productHom o) →
        AreNaturallyEquivalent ((CatInfty.functor ((liftedEdge (nerve.edgeMk g :
          Edge (NFin.pt.{u} n) (NFin.pt m))).map F₀)).hom ≫ ψ (ULift.up (NFin.pt m)))
          (ψ (ULift.up (NFin.pt n)) ≫ CatFamily.productHom o) := by
    intro n m g F hF o hFo
    have : ∀ j, Quasicategory (P j).carrier := fun j => (hE j).2.1
    have h := ((areNaturallyEquivalent_of_natEquiv
      (hnat (NFin.pt n) (NFin.pt m) (nerve.edgeMk g) F hF)).symm.comp_right (E m)).trans
        (hFo.comp_left (α (NFin.pt n)))
    change AreNaturallyEquivalent (_ ≫ α _ ≫ E' (NFin.pt m))
      ((α _ ≫ E' (NFin.pt n)) ≫ CatFamily.productHom o)
    rw [hE', hE']
    exact h
  obtain ⟨s, hsp, hsv, hsF, hsc⟩ := ProductOperators.exists_lift_of_equivalences F₀ NFin.ofULift
    (fun k : L _⦋0⦌ => A.powerFamily hA (card k.down)) (fun k => ComposableArrows.ext₀ rfl)
    ψ (fun k => hψ k.down) (fun {k l} e => by
      obtain ⟨k⟩ := k
      obtain ⟨l⟩ := l
      obtain ⟨n, rfl⟩ : ∃ n, k = NFin.pt n := ⟨_, hpt k⟩
      obtain ⟨m, rfl⟩ : ∃ m, l = NFin.pt m := ⟨_, hpt l⟩
      obtain ⟨g, rfl⟩ := hedge e
      obtain ⟨F, hF⟩ := hc.exists_isAssociatedFunctor
        (nerve.edgeMk g : Edge (NFin.pt.{u} n) (NFin.pt m))
      obtain ⟨o, rfl, hom, hFo⟩ := hop g F hF
      exact ⟨o, hom, hmk _, key _ F hF o hFo⟩)
  refine ⟨s, hsp, fun k => hsv (ULift.up k), fun e he => ?_,
    natEquiv_of_areNaturallyEquivalent hsF⟩
  let e' : Edge (X := L) (L.δ 1 e) (L.δ 0 e) := Edge.mk' e
  suffices h : ∀ {n m : ℕ}
      (a : Edge (X := L) (ULift.up (NFin.pt.{u} n)) (ULift.up (NFin.pt m))),
      NFin.IsInertEdge (NFin.ofULift.app (op ⦋1⦌) a.edge) →
        IsCoCartesianEdge ProductOperators.proj.{w, u} (s.app (op ⦋1⦌) a.edge) from
    h (e'.ofEq (congrArg ULift.up (hpt _)) (congrArg ULift.up (hpt _))) he
  intro n m a ha
  obtain ⟨g, rfl⟩ := hedge a
  obtain ⟨F, hF⟩ := hc.exists_isAssociatedFunctor
    (nerve.edgeMk g : Edge (NFin.pt.{u} n) (NFin.pt m))
  obtain ⟨u₀, hu, rfl, hFu⟩ :=
    hinert g F hF ((congrArg NFin.IsInertEdge (hmk g)).mp ha)
  exact hsc _ u₀ hu (hmk _) (key _ F hF u₀.1 hFu)

end SymmetricMonoidalInfinityCategory

end InfinityCat

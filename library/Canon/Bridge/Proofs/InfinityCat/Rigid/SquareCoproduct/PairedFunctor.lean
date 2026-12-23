import Canon.Bridge.Proofs.InfinityCat.PrLTensor.AlgebraComparison
import Canon.Bridge.Proofs.InfinityCat.Rigid.StableTensorUnique
import Canon.InfinityCat.Rigid
import Canon.Lemmas.InfinityCat.AlgebraPairing
import Canon.Lemmas.Supplements.AlgebrasUnder.Presentable

/-!
# The functor of two variables of a pair of maps of algebras

Two maps of commutative algebras among presentable infinity-categories, from `a` to `b`, give a map
from the pair `(a, a)` to `b` over the fold map: apply both and multiply.  Its functor of two
variables is the exterior product: the tensor product in `b` of the values of the two functors.

## Main results

* `InfinityCat.PrLTensor.exists_isStableTensorProduct_iff`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- Let `J` be a pair of edges followed by a multiplication `m`, in the infinity-category of
infinity-categories.  If `T` is the functor of two variables of `m`, then that of `J` is the pair of
functors followed by `T`. -/
theorem areNaturallyEquivalent_functor_pairing {x₂ x₁ y₂ y₁ : CatInfty.{u} _⦋0⦌} {s : Edge x₂ y₂}
    {m : Edge y₂ y₁} {J : Edge x₂ y₁} (hJ : Nonempty (Edge.CompStruct s m J))
    {r : Fin 2 → Edge x₂ x₁} {r' : Fin 2 → Edge y₂ y₁} {ε : Fin 2 → Edge x₁ y₁}
    {d : Fin 2 → Edge x₂ y₁} (hs : ∀ k, Nonempty (Edge.CompStruct s (r' k) (d k)))
    (hr : ∀ k, Nonempty (Edge.CompStruct (r k) (ε k) (d k)))
    {Y : SSet.{u}} [Quasicategory Y] {β : (CatInfty.obj y₁).obj ⟶ Y} {T : Y ⊗ Y ⟶ Y}
    (hT : AreNaturallyEquivalent ((CatInfty.functor m).hom ≫ β)
      (lift ((CatInfty.functor (r' 0)).hom ≫ β) ((CatInfty.functor (r' 1)).hom ≫ β) ≫ T)) :
    AreNaturallyEquivalent ((CatInfty.functor J).hom ≫ β)
      (lift (CatInfty.functor (r 0)).hom (CatInfty.functor (r 1)).hom ≫
        (((CatInfty.functor (ε 0)).hom ≫ β) ⊗ₘ ((CatInfty.functor (ε 1)).hom ≫ β)) ≫ T) := by
  obtain ⟨cJ⟩ := hJ
  have : Quasicategory (CatInfty.obj y₁).obj := (CatInfty.obj y₁).property
  have key (k : Fin 2) : AreNaturallyEquivalent
      ((CatInfty.functor s).hom ≫ (CatInfty.functor (r' k)).hom ≫ β)
      ((CatInfty.functor (r k)).hom ≫ (CatInfty.functor (ε k)).hom ≫ β) := by
    obtain ⟨c⟩ := hs k
    obtain ⟨c'⟩ := hr k
    have h := ((CatTransfer.areNaturallyEquivalent_functor_compStruct c).symm.trans
      (CatTransfer.areNaturallyEquivalent_functor_compStruct c')).comp_right β
    simpa only [Category.assoc] using h
  have h₁ := ((CatTransfer.areNaturallyEquivalent_functor_compStruct cJ).comp_right β).trans
    ((congrArg (AreNaturallyEquivalent · _) (Category.assoc _ _ _)).mpr
      (hT.comp_left (CatInfty.functor s).hom))
  have h₂ := ((key 0).prod_lift (key 1)).comp_right T
  rw [← Category.assoc, comp_lift] at h₁
  refine h₁.trans ?_
  rwa [← lift_map_assoc] at h₂

/-- Replacement of two functors by equivalent ones, read through equivalences. -/
theorem areNaturallyEquivalent_comp_pair {C₂ C D X Y : SSet.{u}} [Quasicategory D] [Quasicategory Y]
    {J : C₂ ⟶ D} {l : C₂ ⟶ C ⊗ C} {f₀ f₁ : C ⟶ D} {α : C ⟶ X} {β : D ⟶ Y} {γ : Y ⟶ D}
    {i₀ i₁ : X ⟶ Y} {T : Y ⊗ Y ⟶ Y}
    (h : AreNaturallyEquivalent (J ≫ β) (l ≫ ((f₀ ≫ β) ⊗ₘ (f₁ ≫ β)) ≫ T))
    (h₀ : AreNaturallyEquivalent (f₀ ≫ β) (α ≫ i₀)) (h₁ : AreNaturallyEquivalent (f₁ ≫ β) (α ≫ i₁))
    (hβ : AreNaturallyEquivalent (𝟙 D) (β ≫ γ)) :
    AreNaturallyEquivalent J (l ≫ (α ⊗ₘ α) ≫ ((i₀ ⊗ₘ i₁) ≫ T) ≫ γ) := by
  have e₁ := hβ.comp_left J
  have e₂ := (h.trans (((h₀.tensorHom h₁).comp_right T).comp_left l)).comp_right γ
  rw [Category.comp_id] at e₁
  rw [← tensorHom_comp_tensorHom] at e₂
  simpa only [Category.assoc] using e₁.trans ((Category.assoc J β γ) ▸ e₂)

section Values

variable {K X : SSet.{u}} {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {q : X ⟶ K}
  {c : catElements p ⟶ X} (h : IsClassifyingEquivalence p q c)

/-- The value of a diagram at a vertex, compared with the fibre of a fibration that it
classifies. -/
def IsClassifyingEquivalence.value (v : K _⦋0⦌) :
    (CatInfty.obj (p.app (op ⦋0⦌) (ULift.up v))).obj ⟶ (fibre q v : SSet.{u}) :=
  elements.fibreInclusion CatObj.forget p v ≫ fibreMap c h.2.1 v

/-- The comparison of a value with the fibre is the inclusion of the value in the elements. -/
theorem IsClassifyingEquivalence.value_ι (v : K _⦋0⦌) :
    h.value v ≫ (fibre q v).ι = catElements.inclusion p v ≫ c :=
  (Category.assoc (elements.fibreInclusion CatObj.forget p v) _ _).trans
    ((congrArg (elements.fibreInclusion CatObj.forget p v ≫ ·)
      (Straightening.fibreMap_ι c h.2.1 v)).trans
        (Category.assoc (elements.fibreInclusion CatObj.forget p v) _ _).symm)

/-- The value of a diagram is equivalent to the fibre. -/
theorem IsClassifyingEquivalence.isEquivalence_value [Quasicategory K] (v : K _⦋0⦌) :
    IsEquivalence (h.value v) := by
  have := (isCoCartesianFibration_catElementsProj p).1
  have := h.1.1
  exact (isEquivalence_fibreInclusion p v).comp (h.2.isEquivalence_fibreMap v)

/-- The functors of the diagram are the transports of the fibration. -/
theorem IsClassifyingEquivalence.areNaturallyEquivalent_value [Quasicategory K] {s t : K _⦋0⦌}
    (a : Edge s t) {P : (fibre q s : SSet.{u}) ⟶ fibre q t} (hP : IsAssociatedFunctor q a P) :
    AreNaturallyEquivalent ((CatInfty.functor ((Ulift.edgeUp a).map p)).hom ≫ h.value t)
      (h.value s ≫ P) := by
  have hE := isCoCartesianFibration_catElementsProj p
  obtain ⟨hf, hpres, -⟩ := CatTransfer.exists_inverse_preserving hE h.1 h.2
  have := h.1.1
  have := hE.1
  have : Quasicategory (fibre q t : SSet.{u}) := quasicategory_fibre q t
  have : Quasicategory (fibre (catElements.proj p) t : SSet.{u}) := quasicategory_fibre _ t
  obtain ⟨F, hF⟩ := hE.exists_isAssociatedFunctor a
  have h₁ := (hF.areNaturallyEquivalent_comp_fibreMap h.1 c hf hpres hP).comp_left
    (elements.fibreInclusion CatObj.forget p s)
  have h₂ := (areNaturallyEquivalent_fibreInclusion_comp_associated p a F hF).comp_right
    (fibreMap c hf t)
  exact h₂.symm.trans h₁

end Values

namespace PrLTensor

variable {a b : (commutativeAlgebras proj.{w, u}) _⦋0⦌}

section Functors

variable {A B : SymmetricMonoidalInfinityCategory.{u}}
  {cA : catElements (algebraDiagram a) ⟶ A.total} {cB : catElements (algebraDiagram b) ⟶ B.total}
  (hA : IsClassifyingEquivalence (algebraDiagram a) A.proj cA)
  (hB : IsClassifyingEquivalence (algebraDiagram b) B.proj cB)

/-- A map of algebras with the functor `g` underneath has this functor on the fibres over
`{*, 1}`. -/
theorem areNaturallyEquivalent_algebraFunctor_value {e : Edge a b} {g : A.total ⟶ B.total}
    (hg : g ≫ B.proj = A.proj) (h : AreNaturallyEquivalentOver B.proj
      (algebraFunctor e ≫ regularComparison b cB) (regularComparison a cA ≫ g)) :
    AreNaturallyEquivalent (algebraFunctor e ≫ hB.value (NFin.pt 1))
      (hA.value (NFin.pt 1) ≫ underlyingMap g hg) := by
  have := hB.1.1
  obtain ⟨U, u₀, u₁, hU, hUi⟩ := h.exists_invertibleTransformation
  let α : moduleCategory a (regularModule proj a) ⟶ (fibre A.proj (NFin.pt 1) : SSet.{u}) :=
    hA.value (NFin.pt 1)
  let β : moduleCategory b (regularModule proj b) ⟶ (fibre B.proj (NFin.pt 1) : SSet.{u}) :=
    hB.value (NFin.pt 1)
  have eA : α ≫ (fibre A.proj (NFin.pt 1)).ι = regularComparison a cA := hA.value_ι (NFin.pt 1)
  have eB : β ≫ (fibre B.proj (NFin.pt 1)).ι = regularComparison b cB := hB.value_ι (NFin.pt 1)
  have key : AreNaturallyEquivalent (algebraFunctor e ≫ β) (α ≫ underlyingMap g hg) := by
    refine areNaturallyEquivalent_fibre U (u₀.trans ?_) (u₁.trans ?_) ?_ hUi
    · rw [← eB, Category.assoc]
    · rw [← eA, Category.assoc, Category.assoc, underlyingMap, Subcomplex.lift_ι]
    · rw [hU, ← eB, Category.assoc, Category.assoc, fibre_ι_comp]
      simp only [comp_const]
  exact key

/-- The functors of two edges with the same simplex agree. -/
theorem areNaturallyEquivalent_value_of_edge {s t : ℕ} (g : Edge (NFin.pt.{u} s) (NFin.pt t))
    (g' : Edge (NFin.pt.{u + 1} s) (NFin.pt t)) (hg : NFin.ofULift.app (op ⦋1⦌) ⟨g.edge⟩ = g'.edge)
    {P : (fibre B.proj (NFin.pt s) : SSet.{u}) ⟶ fibre B.proj (NFin.pt t)}
    (hP : IsAssociatedFunctor B.proj g P) :
    AreNaturallyEquivalent
      ((CatInfty.functor ((g'.map (algebraSection proj b)).map toCatInfty)).hom ≫
        hB.value (NFin.pt t)) (hB.value (NFin.pt s) ≫ P) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have h : (Ulift.edgeUp g).map (algebraDiagram b) =
      (g'.map (algebraSection proj b)).map toCatInfty :=
    Edge.ext (congrArg
      (fun z => toCatInfty.app (op ⦋1⦌) ((algebraSection proj b).app (op ⦋1⦌) z)) hg)
  have key := hB.areNaturallyEquivalent_value g hP
  rw [h] at key
  exact key

/-- The tensor product of `B` is the multiplication of the algebra `b`. -/
theorem areNaturallyEquivalent_multiplication
    {T : (underlying B.proj : SSet.{u}) ⊗ (underlying B.proj : SSet.{u}) ⟶ underlying B.proj}
    (hT : B.IsTensorProduct T) :
    AreNaturallyEquivalent
      ((CatInfty.functor (((NFin.fold 2).map (algebraSection proj b)).map toCatInfty)).hom ≫
        hB.value (NFin.pt 1))
      (lift ((CatInfty.functor (((NFin.rho 2 0).map (algebraSection proj b)).map toCatInfty)).hom ≫
          hB.value (NFin.pt 1))
        ((CatInfty.functor (((NFin.rho 2 1).map (algebraSection proj b)).map toCatInfty)).hom ≫
          hB.value (NFin.pt 1)) ≫ T) := by
  obtain ⟨F, G, hF, hG, hFG⟩ := hT
  have := hB.1.1
  have : Quasicategory (underlying B.proj : SSet.{u}) := quasicategory_fibre _ _
  have h₁ := areNaturallyEquivalent_value_of_edge hB _ (NFin.fold 2) (ofULift_fold 2) hF
  have h₂ (k : Fin 2) :=
    areNaturallyEquivalent_value_of_edge hB _ (NFin.rho 2 k) (ofULift_rho 2 k) (hG k)
  have h₃ : lift (hB.value (NFin.pt 2) ≫ G 0) (hB.value (NFin.pt 2) ≫ G 1) ≫ T =
      hB.value (NFin.pt 2) ≫ lift (G 0) (G 1) ≫ T :=
    (congrArg (· ≫ T) (comp_lift (hB.value (NFin.pt 2)) (G 0) (G 1)).symm).trans
      (Category.assoc _ _ _)
  exact h₁.trans ((hFG.comp_left _).trans (h₃ ▸ ((h₂ 0).prod_lift (h₂ 1)).comp_right T).symm)

include hA hB in
/-- **The functor of two variables of a pair of maps of algebras.**  Let `J` be the map from the
pair `(a, a)` to `b` that applies `e 0` and `e 1` and multiplies.  Its functor of two variables is
the exterior product of the functors `i 0` and `i 1` underneath, the tensor product in `B` of their
values. -/
theorem exists_isStableTensorProduct_iff {e : Fin 2 → Edge a b} {i : Fin 2 → (A.total ⟶ B.total)}
    (hi : ∀ k, i k ≫ B.proj = A.proj)
    (he : ∀ k, AreNaturallyEquivalentOver B.proj
      (algebraFunctor (e k) ≫ regularComparison b cB) (regularComparison a cA ≫ i k))
    {T : (underlying B.proj : SSet.{u}) ⊗ (underlying B.proj : SSet.{u}) ⟶ underlying B.proj}
    (hT : B.IsTensorProduct T)
    {J : Edge ((algebraSection proj a).app _ (NFin.pt 2))
      ((algebraSection proj b).app _ (NFin.pt 1))} (hJ : IsAlgebraPairing e J) :
    ∃ Q : (CatInfty.obj (toCatInfty.app _ ((algebraSection proj a).app _ (NFin.pt 1)))).obj ⊗
        (CatInfty.obj (toCatInfty.app _ ((algebraSection proj a).app _ (NFin.pt 1)))).obj ⟶
          (CatInfty.obj (toCatInfty.app _ ((algebraSection proj b).app _ (NFin.pt 1)))).obj,
      AreNaturallyEquivalent (CatInfty.functor (J.map toCatInfty)).hom
        (lift (CatInfty.functor (((NFin.rho 2 0).map (algebraSection proj a)).map toCatInfty)).hom
          (CatInfty.functor (((NFin.rho 2 1).map (algebraSection proj a)).map toCatInfty)).hom ≫
            Q) ∧
      (IsStableTensorProduct.{w} Q ↔ IsStableTensorProduct.{w}
        ((underlyingMap (i 0) (hi 0) ⊗ₘ underlyingMap (i 1) (hi 1)) ≫ T)) := by
  obtain ⟨s, ε, d, -, hε, hJ, hs, hr⟩ := hJ
  have := hB.1.1
  have : Quasicategory (underlying B.proj : SSet.{u}) := quasicategory_fibre _ _
  have h := areNaturallyEquivalent_functor_pairing (s := s.map toCatInfty)
    (m := ((NFin.fold 2).map (algebraSection proj b)).map toCatInfty) (J := J.map toCatInfty)
    (r := fun k => ((NFin.rho 2 k).map (algebraSection proj a)).map toCatInfty)
    (r' := fun k => ((NFin.rho 2 k).map (algebraSection proj b)).map toCatInfty)
    (ε := fun k => (ε k).map toCatInfty) (d := fun k => (d k).map toCatInfty)
    (hJ.map fun c => c.map toCatInfty)
    (fun k => (hs k).map fun c => c.map toCatInfty) (fun k => (hr k).map fun c => c.map toCatInfty)
    (β := hB.value (NFin.pt 1)) (T := T) (areNaturallyEquivalent_multiplication hB hT)
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hα := hA.isEquivalence_value (NFin.pt 1)
  have hβ := hB.isEquivalence_value (NFin.pt 1)
  have h' (k : Fin 2) : AreNaturallyEquivalent
      ((CatInfty.functor ((ε k).map toCatInfty)).hom ≫ hB.value (NFin.pt 1))
      (hA.value (NFin.pt 1) ≫ underlyingMap (i k) (hi k)) :=
    (congrArg (fun f => AreNaturallyEquivalent (f ≫ hB.value (NFin.pt 1)) _)
      (functor_eq_algebraFunctor (e k) (e := (ε k).map toCatInfty)
        (congrArg (toCatInfty.app (op ⦋1⦌)) (hε k)))).mpr
          (areNaturallyEquivalent_algebraFunctor_value hA hB (hi k) (he k))
  obtain ⟨_, _, γ, c, c'⟩ := id hβ
  have hγ : IsEquivalence γ := ⟨‹_›, ‹_›, _, c'.symm, c.symm⟩
  have := hα.1
  have := hα.2.1
  refine ⟨(hA.value (NFin.pt 1) ⊗ₘ hA.value (NFin.pt 1)) ≫
    ((underlyingMap (i 0) (hi 0) ⊗ₘ underlyingMap (i 1) (hi 1)) ≫ T) ≫ γ, ?_,
      (isStableTensorProduct_iff_of_isEquivalence hα hα hγ (areNaturallyEquivalent_refl _)).symm⟩
  have : Quasicategory (CatInfty.obj (toCatInfty.app _
    ((algebraSection proj b).app _ (NFin.pt 1)))).obj := (CatInfty.obj _).property
  exact areNaturallyEquivalent_comp_pair h (h' 0) (h' 1) c

end Functors

end PrLTensor

end InfinityCat

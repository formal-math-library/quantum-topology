import Canon.Bridge.Proofs.InfinityCat.PrLTensor.DiagramLift
import Canon.Bridge.Proofs.InfinityCat.PrLTensor.OperatorArrows
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.ReversedMonoidal
import Canon.Lemmas.InfinityCat.Segal.FamilySegal

/-!
# The transports of a family of presentably symmetric monoidal infinity-categories are operators

Let a family of presentably symmetric monoidal infinity-categories be given over a quasicategory
`K`, such that base change between the underlying infinity-categories of its members preserves
colimits.  The Segal equivalences identify the fibre over a vertex of `K` and the set with `n`
points with the `n`-th power of the underlying infinity-category of the member, and the transports
of the family with functors of several variables that preserve colimits in each of them.

See more: Lurie, *Higher algebra*, Proposition 2.4.1.7 and Remark 4.8.1.9.

## Main definitions and results

* `ComplementaryLemmas.FamilyAlgebras.memberFibreIso`: the fibres of a member are fibres of the family.
* `ComplementaryLemmas.FamilyAlgebras.isAssociatedFunctor_memberMap`: the transports of a member.
* `ComplementaryLemmas.FamilyAlgebras.exists_isMultilinear_memberMap`: the transports are operators.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.LocalizationExistence

noncomputable section

namespace ComplementaryLemmas.FamilyAlgebras

/-- Squares that commute up to natural equivalence paste. -/
theorem areNaturallyEquivalent_paste {A B C A' B' C' : SSet.{u}} [Quasicategory C']
    {f : A ⟶ B} {g : B ⟶ C} {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'} {f' : A' ⟶ B'} {g' : B' ⟶ C'}
    (h : AreNaturallyEquivalent (f ≫ b) (a ≫ f')) (h' : AreNaturallyEquivalent (g ≫ c) (b ≫ g')) :
    AreNaturallyEquivalent ((f ≫ g) ≫ c) (a ≫ f' ≫ g') := by
  have h₁ := h'.comp_left f
  have h₂ := h.comp_right g'
  rw [Category.assoc, Category.assoc] at h₂
  rw [Category.assoc]
  exact h₁.trans h₂

variable {X K : SSet.{u}} (q : X ⟶ K ⊗ NFin.{u})

/-- The fibres of a member of a family are the fibres of the family. -/
def memberFibreIso (x : (K ⊗ NFin.{u} : SSet.{u}) _⦋0⦌) :
    (fibre (familyFibreProj q x.1) x.2 : SSet.{u}) ≅ (fibre q x : SSet.{u}) where
  hom := Subcomplex.lift ((fibre (familyFibreProj q x.1) x.2).ι ≫
      (fibre (q ≫ fst K NFin.{u}) x.1).ι) (range_le_fibre q x _ (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, fibre_ι_comp, comp_const, const_comp]
      rfl
    · rw [Category.assoc, Category.assoc, const_comp]
      exact fibre_ι_comp (familyFibreProj q x.1) x.2))
  inv := Subcomplex.lift (Subcomplex.lift (fibre q x).ι
      (range_le_fibre (q ≫ fst K NFin.{u}) x.1 _ (by
        rw [← Category.assoc, fibre_ι_comp, const_comp]
        rfl)))
    (range_le_fibre (familyFibreProj q x.1) x.2 _ (by
      rw [familyFibreProj, Subcomplex.lift_ι_assoc, ← Category.assoc, fibre_ι_comp, const_comp]
      rfl))
  hom_inv_id := by
    rw [← cancel_mono (fibre _ x.2).ι, ← cancel_mono (fibre (q ≫ fst K NFin.{u}) x.1).ι]
    simp [Subcomplex.lift_ι]
  inv_hom_id := by
    rw [← cancel_mono (fibre q x).ι]
    simp [Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]

/-- The inclusions of the two fibres agree. -/
theorem memberFibreIso_hom_ι (x : (K ⊗ NFin.{u} : SSet.{u}) _⦋0⦌) :
    (memberFibreIso q x).hom ≫ (fibre q x).ι =
      (fibre (familyFibreProj q x.1) x.2).ι ≫ (fibre (q ≫ fst K NFin.{u}) x.1).ι := by
  rw [memberFibreIso, Subcomplex.lift_ι]

/-- A functor between the fibres of a family, as one between the fibres of members. -/
abbrev memberMap {x y : (K ⊗ NFin.{u} : SSet.{u}) _⦋0⦌}
    (P : (fibre q x : SSet.{u}) ⟶ (fibre q y : SSet.{u})) :
    (fibre (familyFibreProj q x.1) x.2 : SSet.{u}) ⟶ fibre (familyFibreProj q y.1) y.2 :=
  (memberFibreIso q x).hom ≫ P ≫ (memberFibreIso q y).inv

variable {q}

/-- A transport of a family along an edge of pointed finite sets is one of the member. -/
theorem isAssociatedFunctor_memberMap (s : K _⦋0⦌) {v v' : NFin.{u} _⦋0⦌} (a : Edge v v')
    {P : (fibre q (s, v) : SSet.{u}) ⟶ (fibre q (s, v') : SSet.{u})}
    (hP : IsAssociatedFunctor q (pairEdge (Edge.id s) a) P) :
    IsAssociatedFunctor (familyFibreProj q s) a (memberMap q (x := (s, v)) (y := (s, v')) P) :=
  IsAssociatedFunctor.of_isPullback_named (isPullback_familyFibre q s) (v := (s, v))
    (v' := (s, v')) a (pairEdge (Edge.id s) a)
    (Prod.ext (InfinityCat.const_app_edge (Y := NFin.{u}) s a.edge) rfl)
    (Prod.ext (InfinityCat.const_app_vertex (X := NFin.{u}) s v) rfl)
    (Prod.ext (InfinityCat.const_app_vertex (X := NFin.{u}) s v') rfl)
    (e := memberFibreIso q (s, v)) (memberFibreIso_hom_ι q (s, v))
    (e' := memberFibreIso q (s, v')) (memberFibreIso_hom_ι q (s, v')) hP

/-- Functors between fibres compose as functors between fibres of members. -/
theorem memberMap_comp {x y z : (K ⊗ NFin.{u} : SSet.{u}) _⦋0⦌}
    (P : (fibre q x : SSet.{u}) ⟶ (fibre q y : SSet.{u}))
    (P' : (fibre q y : SSet.{u}) ⟶ (fibre q z : SSet.{u})) :
    memberMap q P ≫ memberMap q P' = memberMap q (P ≫ P') := by
  simp only [memberMap, Category.assoc, Iso.inv_hom_id_assoc]

variable [Quasicategory K] (hq : IsCoCartesianFamily q)

include hq in
/-- Transport between members commutes with the projections to the underlying categories. -/
theorem areNaturallyEquivalent_memberMap_comp_rho {s t : K _⦋0⦌} (f : Edge s t) {m : ℕ}
    (j : Fin m) {P : (fibre q (s, NFin.pt m) : SSet.{u}) ⟶ (fibre q (t, NFin.pt m) : SSet.{u})}
    (hP : IsAssociatedFunctor q (pairEdge f (Edge.id (NFin.pt m))) P)
    {T : (fibre q (s, NFin.pt 1) : SSet.{u}) ⟶ (fibre q (t, NFin.pt 1) : SSet.{u})}
    (hT : IsAssociatedFunctor q (pairEdge f (Edge.id (NFin.pt 1))) T)
    {Gs : (fibre (familyFibreProj q s) (NFin.pt m) : SSet.{u}) ⟶
      fibre (familyFibreProj q s) (NFin.pt 1)}
    (hGs : IsAssociatedFunctor (familyFibreProj q s) (NFin.rho m j) Gs)
    {Gt : (fibre (familyFibreProj q t) (NFin.pt m) : SSet.{u}) ⟶
      fibre (familyFibreProj q t) (NFin.pt 1)}
    (hGt : IsAssociatedFunctor (familyFibreProj q t) (NFin.rho m j) Gt) :
    AreNaturallyEquivalent
      (memberMap q (x := (s, NFin.pt m)) (y := (t, NFin.pt m)) P ≫ Gt)
      (Gs ≫ memberMap q (x := (s, NFin.pt 1)) (y := (t, NFin.pt 1)) T) := by
  have := quasicategory_tensor_NFin K
  have hq' := hq.1
  have := hq'.1
  have hqt := (hq.2 t).isCoCartesianFibration
  have := hqt.1
  have : ∀ v, Quasicategory (fibre (familyFibreProj q t) v : SSet.{u}) :=
    fun _ => quasicategory_fibre _ _
  have : Quasicategory (fibre q (t, NFin.pt 1) : SSet.{u}) := quasicategory_fibre q _
  obtain ⟨Rs, hRs⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq'
    (pairEdge (Edge.id s) (NFin.rho m j))
  obtain ⟨Rt, hRt⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq'
    (pairEdge (Edge.id t) (NFin.rho m j))
  obtain ⟨D, hD⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq'
    (pairEdge f (NFin.rho m j))
  let c := pairCompStruct (Edge.CompStruct.compId f) (Edge.CompStruct.idComp (NFin.rho.{u} m j))
  let d := pairCompStruct (Edge.CompStruct.idComp f) (Edge.CompStruct.compId (NFin.rho.{u} m j))
  have h₁ : AreNaturallyEquivalent (P ≫ Rt) D :=
    hP.areNaturallyEquivalent_triangle hq' c.simplex c.d₂ c.d₀ c.d₁ hRt hD
  have h₂ : AreNaturallyEquivalent (Rs ≫ T) D :=
    hRs.areNaturallyEquivalent_triangle hq' d.simplex d.d₂ d.d₀ d.d₁ hT hD
  have h₃ := IsAssociatedFunctor.areNaturallyEquivalent hqt rfl hGt
    (isAssociatedFunctor_memberMap t (NFin.rho.{u} m j) hRt)
  have h₄ := IsAssociatedFunctor.areNaturallyEquivalent (hq.2 s).isCoCartesianFibration rfl
    (isAssociatedFunctor_memberMap s (NFin.rho.{u} m j) hRs) hGs
  have h₅ := ((h₁.trans h₂.symm).comp_right (memberFibreIso q (t, NFin.pt 1)).inv).comp_left
    (memberFibreIso q (s, NFin.pt m)).hom
  refine (h₃.comp_left _).trans ?_
  refine AreNaturallyEquivalent.trans ?_ (h₄.comp_right _)
  exact (congrArg₂ AreNaturallyEquivalent (memberMap_comp P Rt) (memberMap_comp Rs T)).mpr h₅

/-- The member of a family at a vertex of the parameters. -/
abbrev familyMember (s : K _⦋0⦌) : SymmetricMonoidalInfinityCategory.{u} :=
  ⟨_, familyFibreProj q s, hq.2 s⟩

variable {hq} (hC : ∀ s, (familyMember hq s).IsPresentablySymmetricMonoidal.{w})
  {G : ∀ (s : K _⦋0⦌) (n : ℕ), Fin n → ((fibre (familyFibreProj q s) (NFin.pt n) : SSet.{u}) ⟶
      fibre (familyFibreProj q s) (NFin.pt 1))}
  (hG : ∀ s n i, IsAssociatedFunctor (familyFibreProj q s) (NFin.rho n i) (G s n i))
  (hE : ∀ s n, IsEquivalence (piSSetLift (G s n)))

include hG hE in
/-- **The transports of a family of presentably symmetric monoidal infinity-categories are
operators**, if those of the underlying infinity-categories preserve colimits. -/
theorem exists_isMultilinear_memberMap {s t : K _⦋0⦌} (f : Edge s t)
    {T : (fibre q (s, NFin.pt 1) : SSet.{u}) ⟶ (fibre q (t, NFin.pt 1) : SSet.{u})}
    (hT : IsAssociatedFunctor q (pairEdge f (Edge.id (NFin.pt 1))) T)
    (hTc : SSet.PreservesSmallColimits.{w}
      (memberMap q (x := (s, NFin.pt 1)) (y := (t, NFin.pt 1)) T))
    {n m : ℕ} (a : FinPtd.of.{u} n ⟶ FinPtd.of m)
    {P : (fibre q (s, NFin.pt n) : SSet.{u}) ⟶ (fibre q (t, NFin.pt m) : SSet.{u})}
    (hP : IsAssociatedFunctor q (pairEdge f (nerve.edgeMk a)) P) :
    ∃ o : PresentableFamily.toCatFamily ((familyMember hq s).powerFamily (hC s) n) ⟶
        PresentableFamily.toCatFamily ((familyMember hq t).powerFamily (hC t) m),
      CatFamily.index o = a ∧ PresentableFamily.IsMultilinear.{w} o ∧
        AreNaturallyEquivalent
          (memberMap q (x := (s, NFin.pt n)) (y := (t, NFin.pt m)) P ≫ piSSetLift (G t m))
          (piSSetLift (G s n) ≫ CatFamily.productHom o) := by
  have := quasicategory_tensor_NFin K
  have hq' := hq.1
  have := hq'.1
  have : Quasicategory (fibre q (t, NFin.pt m) : SSet.{u}) := quasicategory_fibre q _
  have : Quasicategory (piSSet fun _ : Fin m => (fibre (familyFibreProj q t) (NFin.pt 1) :
    SSet.{u})) := (hE t m).2.1
  obtain ⟨P₁, hP₁⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq'
    (pairEdge (Edge.id s) (nerve.edgeMk a : Edge (NFin.pt.{u} n) (NFin.pt m)))
  obtain ⟨P₂, hP₂⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq'
    (pairEdge f (Edge.id (NFin.pt.{u} m)))
  let c := pairCompStruct (Edge.CompStruct.idComp f)
    (Edge.CompStruct.compId (nerve.edgeMk a : Edge (NFin.pt.{u} n) (NFin.pt m)))
  have h₀ : AreNaturallyEquivalent (P₁ ≫ P₂) P :=
    hP₁.areNaturallyEquivalent_triangle hq' c.simplex c.d₂ c.d₀ c.d₁ hP₂ hP
  obtain ⟨o₁, hi₁, hm₁, h₁⟩ :=
    SymmetricMonoidalInfinityCategory.exists_isMultilinear_transport (C := familyMember hq s)
      (hG s) (hC s) (hE s) a _ (isAssociatedFunctor_memberMap s _ hP₁)
  obtain ⟨o₂, hm₂, hi₂, h₂⟩ := PresentableFamily.exists_isMultilinear_of_bijective
    (fun _ : Fin m => (familyMember hq s).underlyingObj (hC s))
    (fun _ : Fin m => (familyMember hq t).underlyingObj (hC t)) some id (fun _ => rfl)
    (fun _ _ h => Option.some.inj h)
    (fun _ => memberMap q (x := (s, NFin.pt 1)) (y := (t, NFin.pt 1)) T) fun _ => hTc
  have h₃ := PresentableFamily.productHom_eq_lift (o := o₂) id
    (fun _ => memberMap q (x := (s, NFin.pt 1)) (y := (t, NFin.pt 1)) T)
    (fun j => congrFun hi₂ j) fun j => h₂ j _
  refine ⟨o₁ ≫ o₂.1, ?_, PresentableFamily.isMultilinear_comp hm₁ hm₂, ?_⟩
  · subst hi₁
    change CatFamily.compIndex (CatFamily.index o₁) (CatFamily.index o₂.1) = _
    rw [hi₂]
    exact funext fun i => Option.bind_fun_some _
  · have h₄ : AreNaturallyEquivalent
        (memberMap q (x := (s, NFin.pt m)) (y := (t, NFin.pt m)) P₂ ≫ piSSetLift (G t m))
        (piSSetLift (G s m) ≫ CatFamily.productHom o₂.1) := by
      rw [h₃]
      exact AreNaturallyEquivalent.piSSet_lift fun j =>
        areNaturallyEquivalent_memberMap_comp_rho hq f j hP₂ hT (hG s m j) (hG t m j)
    have h₅ : AreNaturallyEquivalent
        (memberMap q (x := (s, NFin.pt n)) (y := (t, NFin.pt m)) P)
        (memberMap q (x := (s, NFin.pt n)) (y := (s, NFin.pt m)) P₁ ≫
          memberMap q (x := (s, NFin.pt m)) (y := (t, NFin.pt m)) P₂) :=
      (congrArg (AreNaturallyEquivalent _) (memberMap_comp P₁ P₂)).mpr
        ((h₀.symm.comp_right _).comp_left _)
    exact (h₅.comp_right _).trans (areNaturallyEquivalent_paste h₁ h₄)

end ComplementaryLemmas.FamilyAlgebras

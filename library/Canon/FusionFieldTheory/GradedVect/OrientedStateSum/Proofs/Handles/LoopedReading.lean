/-
The looped reading of a marked space over two hubs, and its values at pinned families.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.PinnedLoops

/-!
# The looped reading

A marked space over a hub is read in the hub of a part whose map to the first is a weak
equivalence, then in a second hub and there in bimodule functors.  When a family of pinned edges
of the marked space goes in the first hub to the image of a family of arrows of the part, up to
homotopy, the loops of the family are read as those arrows, naturally in the paths of the
parameters, so as their images in the target of the loops.

## Main results

* `FusionFieldTheory.Handles.HomReading.exists_through`: **readings through a span of hubs.**
* `FusionFieldTheory.Handles.exists_reading_family`: **families are read as their arrows below.**
* `FusionFieldTheory.Handles.exists_looped_family`: **and as their images in the loops.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat
  HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (pt isMarked_cells edgeFunctor arrFunctor pairPins objMark)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

namespace HomReading

variable {S T : Type*} [Bicategory S] [Bicategory T]

/-- **Readings through a span of hubs.**  A family is read in the source of a span whose first
leg is by equivalences of categories of morphisms, then through the second leg and a reading by
equivalences in that of the last objects. -/
theorem exists_through {R U S' T' : Type*} [Bicategory R] [Bicategory U] [Bicategory S']
    [Bicategory T'] {ι : Type*} {M : ι → R} {x : ι → T'} {y : ι → S'} (E₀ : HomReading M x)
    (hE₀ : ∀ i j, (E₀.hom i j).IsEquivalence) (G : Pseudofunctor S' T)
    (hG : ∀ i j, (G.toPrelaxFunctor.mapFunctor (y i) (y j)).IsEquivalence)
    (J : Pseudofunctor S' T') (F : Pseudofunctor U T) (a : ι → U)
    (e : ∀ i, Equivalence (G.obj (y i)) (F.obj (a i)))
    (e' : ∀ i, Equivalence (x i) (J.obj (y i))) :
    ∃ (E₁ : HomReading a y) (E₂ : HomReading y M),
      (∀ i j, Nonempty (E₁.hom i j ⋙ G.toPrelaxFunctor.mapFunctor (y i) (y j) ≅
        F.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙ conjFunctor (e i) (e j))) ∧
      ∀ i j, Nonempty (E₂.hom i j ⋙ E₀.hom i j ≅
        J.toPrelaxFunctor.mapFunctor (y i) (y j) ⋙ conjFunctor (e' i) (e' j)) := by
  let I := ofPseudofunctor (Pseudofunctor.id S') y
  have hI : ∀ i j, (I.hom i j).IsEquivalence := fun i j =>
    inferInstanceAs (𝟭 (y i ⟶ y j)).IsEquivalence
  have hI' : ∀ i j,
      ((Pseudofunctor.id T').toPrelaxFunctor.mapFunctor (x i) (x j)).IsEquivalence := fun i j =>
    inferInstanceAs (𝟭 (x i ⟶ x j)).IsEquivalence
  obtain ⟨E₁, h₁⟩ := exists_of_equivalences (M := y) (x := y) I G hI hG F a e
  obtain ⟨E₂, h₂⟩ := exists_of_equivalences E₀ (Pseudofunctor.id T') hE₀ hI' J y e'
  exact ⟨E₁, E₂, fun i j => (h₁ i j).map fun t =>
      Functor.isoWhiskerLeft _ (Functor.leftUnitor _).symm ≪≫ t,
    fun i j => (h₂ i j).map fun t =>
      Functor.isoWhiskerLeft _ (Functor.rightUnitor _).symm ≪≫ t⟩

end HomReading

/-- An equality of marks gives an equivalence along which conjugation does not change the
points. -/
theorem exists_equivalence_point {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a a' : MarkedBicat h} (ha : a' = a) :
    ∃ e : Equivalence a' a,
      Nonempty (HomReading.conjFunctor e e ⋙ pointFunctor a' a' ≅ pointFunctor a a) := by
  subst ha
  refine ⟨Equivalence.id a', ⟨Functor.isoWhiskerRight (NatIso.ofComponents
    (fun f => (λ_ (f ≫ 𝟙 a')) ≪≫ ρ_ f) fun {f g} η => ?_ :
      HomReading.conjFunctor (Equivalence.id a') (Equivalence.id a') ≅ 𝟭 _) _ ≪≫
        Functor.leftUnitor _⟩⟩
  change 𝟙 a' ◁ (η ▷ 𝟙 a') ≫ (λ_ (g ≫ 𝟙 a')).hom ≫ (ρ_ g).hom =
    ((λ_ (f ≫ 𝟙 a')).hom ≫ (ρ_ f).hom) ≫ η
  bicategory

section Edges

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} (hX : IsCompleteNFoldSegal X) {x y : X.Obj}

/-- **A family of pinned edges with the image of a family of arrows is read as their edges.** -/
theorem exists_edge_iso {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    {τ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked τ} (G : MarkMap h (isMarked_cells hX))
    {a b : MarkedBicat h} {K : SSet.{0}} (Q : K ⟶ (W.obj (op ⦋1⦌)).obj (op ⦋0⦌))
    (σ : K ⟶ (X.homSpace x y).obj (op (zeroIndex (n + 1))))
    (hQ : Q ≫ (G.space.app (op ⦋1⦌)).app (op ⦋0⦌) =
      σ ≫ objLevel _ ≫ (pairPins X x y).app (op ⦋0⦌))
    (f : K _⦋0⦌ → (a ⟶ b)) (hf : ∀ c, (f c).edge = Q.app (op ⦋0⦌) c) :
    ∃ i : ∀ c, (G.pseudofunctor.toPrelaxFunctor.mapFunctor a b ⋙ pointFunctor _ _).obj (f c) ≅
        (edgeFunctor hX x y).obj (hoCat.mk (σ.app (op ⦋0⦌) c)),
      ∀ (δ : Δ[1] ⟶ K) (c c' : K _⦋0⦌) (h₀ : intervalVertex 0 ≫ δ = SSet.const c)
        (h₁ : intervalVertex 1 ≫ δ = SSet.const c') (η : f c ⟶ f c'),
        HoPoint.arrow (hZ := h.isPinned.segal 1) η = (pathArrow (δ ≫ Q)).map (constMap _) →
          (G.pseudofunctor.toPrelaxFunctor.mapFunctor a b ⋙ pointFunctor _ _).map η ≫ (i c').hom =
            (i c).hom ≫ (edgeFunctor hX x y).map (pathHom (δ ≫ σ)
              (intervalVertex_comp_family σ h₀) (intervalVertex_comp_family σ h₁)) := by
  have e : ∀ c, (G.pseudofunctor.toPrelaxFunctor.mapFunctor a b ⋙ pointFunctor _ _).obj (f c) =
      (edgeFunctor hX x y).obj (hoCat.mk (σ.app (op ⦋0⦌) c)) := fun c =>
    congrArg HoPoint.mk ((congrArg _ (hf c)).trans (congrArg (fun t => t.app (op ⦋0⦌) c) hQ))
  refine ⟨fun c => eqToIso (e c), fun δ c c' h₀ h₁ η hη => ?_⟩
  simp only [eqToIso.hom]
  refine comp_eqToHom_of_arrow_eq (e c) (e c') (Eq.trans ?_
    (arrow_edgeFunctor_map_pathHom hX _ _ _).symm)
  refine (HoPoint.arrow_map (G.space.app (op ⦋1⦌)) η).trans ?_
  rw [hη, HoArrow.map_map, ← constMap_naturality, ← HoArrow.map_map, pathArrow_map,
    Category.assoc, hQ, Category.assoc]

variable {X' : NUpleSimplicialSpace.{0} (n + 2)} (hX' : IsCompleteNFoldSegal X') {x' : X'.Obj}

open MonoidalCategory in
/-- **Families read in the source of an equivalence of hubs are their arrows there**: a family of
pinned edges whose image in the second hub is homotopic to that of a family of arrows of the first
is read in the first as these arrows, naturally in the paths of the parameters. -/
theorem exists_reading_family (G : MarkMap (isMarked_cells hX) (isMarked_cells hX'))
    [(G.pseudofunctor.toPrelaxFunctor.mapFunctor (pt hX x) (pt hX x)).Full]
    [(G.pseudofunctor.toPrelaxFunctor.mapFunctor (pt hX x) (pt hX x)).Faithful]
    {T : X.homSpace x x ⟶ X'.homSpace x' x'}
    (hG : edgeFunctor hX x x ⋙ HoPoint.map (hZ' := (isMarked_cells hX').isPinned.segal 1)
        (G.space.app (op ⦋1⦌)) ≅ hoCat.map T ⋙ edgeFunctor hX' x' x')
    {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    {τ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked τ} (F : MarkMap h (isMarked_cells hX'))
    {a : MarkedBicat h} (E : (a ⟶ a) ⥤ (pt hX x ⟶ pt hX x))
    (hE : E ⋙ G.pseudofunctor.toPrelaxFunctor.mapFunctor (pt hX x) (pt hX x) ⋙ pointFunctor _ _ ≅
      F.pseudofunctor.toPrelaxFunctor.mapFunctor a a ⋙ pointFunctor _ _)
    {K : SSet.{0}} (Q : K ⟶ (W.obj (op ⦋1⦌)).obj (op ⦋0⦌))
    (σ' : K ⟶ (X'.homSpace x' x').obj (op (zeroIndex (n + 1))))
    (hQ : Q ≫ (F.space.app (op ⦋1⦌)).app (op ⦋0⦌) =
      σ' ≫ objLevel _ ≫ (pairPins X' x' x').app (op ⦋0⦌))
    (f : K _⦋0⦌ → (a ⟶ a)) (hf : ∀ c, (f c).edge = Q.app (op ⦋0⦌) c)
    (σ : K ⟶ (X.homSpace x x).obj (op (zeroIndex (n + 1))))
    (H : K ⊗ Δ[1] ⟶ (X'.homSpace x' x').obj (op (zeroIndex (n + 1)))) (hH₀ : SSet.ι₀ ≫ H = σ')
    (hH₁ : SSet.ι₁ ≫ H = σ ≫ T.app (op (zeroIndex (n + 1)))) :
    ∃ i : ∀ c, E.obj (f c) ≅ (arrFunctor hX x x).obj (hoCat.mk (σ.app (op ⦋0⦌) c)),
      ∀ (δ : Δ[1] ⟶ K) (c c' : K _⦋0⦌) (u₀ : intervalVertex 0 ≫ δ = SSet.const c)
        (u₁ : intervalVertex 1 ≫ δ = SSet.const c') (η : f c ⟶ f c'),
        HoPoint.arrow (hZ := h.isPinned.segal 1) η = (pathArrow (δ ≫ Q)).map (constMap _) →
          E.map η ≫ (i c').hom = (i c).hom ≫ (arrFunctor hX x x).map (pathHom (δ ≫ σ)
            (intervalVertex_comp_family σ u₀) (intervalVertex_comp_family σ u₁)) := by
  obtain ⟨i₁, hi₁⟩ := exists_edge_iso hX' F Q σ' hQ f hf
  obtain ⟨i₂, hi₂⟩ := exists_iso_of_homotopy H hH₀ hH₁
  let R := G.pseudofunctor.toPrelaxFunctor.mapFunctor (pt hX x) (pt hX x) ⋙ pointFunctor _ _
  let jR : arrFunctor hX x x ⋙ R ≅ hoCat.map T ⋙ edgeFunctor hX' x' x' :=
    NatIso.ofComponents (fun q => hG.app q) fun {q q'} g => hG.hom.naturality g
  let L : ∀ c, R.obj (E.obj (f c)) ≅
      R.obj ((arrFunctor hX x x).obj (hoCat.mk (σ.app (op ⦋0⦌) c))) := fun c =>
    hE.app (f c) ≪≫ i₁ c ≪≫ (edgeFunctor hX' x' x').mapIso (i₂ c) ≪≫
      (jR.app (hoCat.mk (σ.app (op ⦋0⦌) c))).symm
  refine ⟨fun c => R.preimageIso (L c), fun δ c c' u₀ u₁ η hη => R.map_injective ?_⟩
  rw [R.map_comp, R.map_comp, Functor.preimageIso_hom, Functor.preimageIso_hom, R.map_preimage,
    R.map_preimage]
  have n₁ := hE.hom.naturality η
  have n₂ := hi₁ δ c c' u₀ u₁ η hη
  have n₃ := congrArg (edgeFunctor hX' x' x').map (hi₂ δ c c' u₀ u₁)
  rw [Functor.map_comp, Functor.map_comp] at n₃
  have n₄ := jR.inv.naturality (pathHom (δ ≫ σ) (intervalVertex_comp_family σ u₀)
    (intervalVertex_comp_family σ u₁))
  have n₅ : (hoCat.map T).map (pathHom (δ ≫ σ) (intervalVertex_comp_family σ u₀)
      (intervalVertex_comp_family σ u₁)) = pathHom (δ ≫ σ ≫ T.app (op (zeroIndex (n + 1))))
        (intervalVertex_comp_family _ u₀) (intervalVertex_comp_family _ u₁) :=
    map_pathHom T _ _ _ ((congrArg (intervalVertex 0 ≫ ·) (Category.assoc _ _ _)).trans
      (intervalVertex_comp_family _ u₀)) ((congrArg (intervalVertex 1 ≫ ·)
        (Category.assoc _ _ _)).trans (intervalVertex_comp_family _ u₁))
  rw [Functor.comp_map, n₅] at n₄
  exact ((CommSq.mk n₁.symm).horiz_comp ((CommSq.mk n₂.symm).horiz_comp
    ((CommSq.mk n₃.symm).horiz_comp (CommSq.mk n₄.symm)))).w.symm

end Edges

section Loops

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} (hX : IsCompleteNFoldSegal X) {x : X.Obj}
  {Z : NUpleSimplicialSpace.{0} (n + 1)} {C : Type*} [Category C] (L : C ⥤ hoCat Z)
  [L.IsEquivalence]
  (T : X.homSpace x x ⟶ Z) {E : (pt hX x ⟶ pt hX x) ⥤ C}

/-- **Arrows read through the target of the loops** are their images there. -/
theorem exists_looped_family (hE : arrFunctor hX x x ⋙ E ⋙ L ≅ hoCat.map T) {K : SSet.{0}}
    (σ : K ⟶ (X.homSpace x x).obj (op (zeroIndex (n + 1)))) :
    ∃ i : ∀ c, E.obj ((arrFunctor hX x x).obj (hoCat.mk (σ.app (op ⦋0⦌) c))) ≅
        L.inv.obj (hoCat.mk (show Z.Obj from (σ ≫ T.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) c)),
      ∀ (δ : Δ[1] ⟶ K) (c c' : K _⦋0⦌) (u₀ : intervalVertex 0 ≫ δ = SSet.const c)
        (u₁ : intervalVertex 1 ≫ δ = SSet.const c'),
        E.map ((arrFunctor hX x x).map (pathHom (δ ≫ σ)
            (intervalVertex_comp_family σ u₀) (intervalVertex_comp_family σ u₁))) ≫ (i c').hom =
          (i c).hom ≫ L.inv.map (pathHom (δ ≫ σ ≫ T.app (op (zeroIndex (n + 1))))
            (intervalVertex_comp_family _ u₀) (intervalVertex_comp_family _ u₁)) := by
  let N : arrFunctor hX x x ⋙ E ≅ hoCat.map T ⋙ L.inv :=
    (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ L.asEquivalence.unitIso ≪≫
      Functor.isoWhiskerRight hE L.inv
  refine ⟨fun c => N.app (hoCat.mk (σ.app (op ⦋0⦌) c)), fun δ c c' u₀ u₁ => ?_⟩
  refine (N.hom.naturality (pathHom (δ ≫ σ) (intervalVertex_comp_family σ u₀)
    (intervalVertex_comp_family σ u₁))).trans (congrArg _ (congrArg L.inv.map ?_))
  exact map_pathHom T _ _ _ ((congrArg (intervalVertex 0 ≫ ·) (Category.assoc _ _ _)).trans
      (intervalVertex_comp_family _ u₀)) ((congrArg (intervalVertex 1 ≫ ·)
        (Category.assoc _ _ _)).trans (intervalVertex_comp_family _ u₁))

end Loops

end FusionFieldTheory.Handles

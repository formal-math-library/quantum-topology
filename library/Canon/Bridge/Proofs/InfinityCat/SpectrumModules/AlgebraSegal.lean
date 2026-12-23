import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.SymmetricMonoidal
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.PresentablyMonoidalOfValues
import Canon.InfinityCat.OperadAlgebra
import Canon.InfinityCat.PresentablyMonoidal
import Canon.Lemmas.InfinityCat.CatInftyTimes.AlgebraDiagram
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.PiLift
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.InfinityCat.SymmetricMonoidalOfValues
import Canon.Lemmas.InfinityCat.UnitalLifts.Basic

/-!
# The diagram of an algebra in presentable infinity-categories satisfies the Segal condition

For an algebra `A` in `Pr^{L,⊗}` over `N(Fin_*)` the edge at `ρ^i` is coCartesian, so it is the
morphism to the member `i` followed by an invertible edge.  The functor that the diagram of `A`
gives at `ρ^i` is therefore a projection followed by an equivalence, and the functor at the fold
map of two points preserves small colimits in each variable.

See more: Lurie, *Higher algebra*, Proposition 2.4.1.7 and Proposition 4.8.1.15.

## Main results

* `InfinityCat.PrLTensor.isEquivalence_pi_diagramFunctor_rho`: the Segal condition.
* `InfinityCat.PrLTensor.preservesColimitsInEachVariable_of_diagramFunctor`: a functor of two
  variables that corresponds to the fold map preserves colimits in each variable.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet Limits
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.PrLTensor

open PresentableFamily

/-- The map that takes a family of presentable infinity-categories to the product of its
members. -/
abbrev toCatInfty : PrLTensor.{w, u} ⟶ CatInfty.{u} :=
  inclusion ≫ CatInftyTimes.product

/-- The family at a vertex. -/
abbrev vertexFamily (x : PrLTensor.{w, u} _⦋0⦌) : PresentableFamily.subcategory.{w, u}.Obj :=
  EnrichedFunctor.obj x ⟨⟨0⟩⟩

/-- The edge of the operad of a morphism of families. -/
abbrev homEdge {X Y : PresentableFamily.subcategory.{w, u}.Obj} (f : X ⟶ Y) :
    PrLTensor.{w, u} _⦋1⦌ :=
  (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app _ (ComposableArrows.mk₁ f)

/-- Every edge of the operad is the edge of a morphism of families. -/
theorem exists_eq_homEdge (s : PrLTensor.{w, u} _⦋1⦌) :
    ∃ (X Y : PresentableFamily.subcategory.{w, u}.Obj) (f : X ⟶ Y), s = homEdge f :=
  ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ s⟩

/-- The functor of products at the edge of a morphism of families. -/
theorem mapOf_toCatInfty_homEdge {X Y : PresentableFamily.subcategory.{w, u}.Obj} (f : X ⟶ Y) :
    (CatInfty.mapOf (toCatInfty.app (op ⦋1⦌) (homEdge f))).hom =
      CatFamily.productHom (show toCatFamily X ⟶ toCatFamily Y from f.1) := by
  refine (CatInftyTimes.mapOf_product (inclusion.app _ (homEdge f))).trans ?_
  refine congrArg CatFamily.productHom ?_
  change (CoherentNerve.underlying (EnrichedFunctor.comp SSet
    (CoherentNerve.ofOrderFunctor _) PresentableFamily.subcategory.{w, u}.inclusion)).map _ = _
  rw [CoherentNerve.underlying_comp_map, CoherentNerve.underlying_ofOrderFunctor_map_edgePath]
  refine (CoherentNerve.underlying_map PresentableFamily.subcategory.{w, u}.inclusion
    (x := X) (y := Y) f).trans ?_
  refine (homEquiv' _ _).symm_apply_eq.2 ?_
  exact congrArg Subtype.val
    ((SSet.unitHomEquiv (PresentableFamily.subcategory.hom X Y : SSet.{u})).apply_symm_apply
      ⟨homEquiv' _ _ f.1, f.2⟩)

/-- The source of the edge of a morphism of families is the vertex of the source family. -/
theorem δ_one_homEdge {X Y : PresentableFamily.subcategory.{w, u}.Obj} (f : X ⟶ Y) :
    PrLTensor.{w, u}.δ 1 (homEdge f) =
      (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋0⦌)
        (nerveEquiv.symm X) :=
  (δ_naturality_apply (CoherentNerve.ofNerve _) 1 (ComposableArrows.mk₁ f)).symm.trans
    (congrArg _ (ComposableArrows.ext₀ rfl))

/-- The morphism to a member gives the projection of the product. -/
theorem productHom_memberHom (X : PresentableFamily.subcategory.{w, u}.Obj) (i : Fin X.1) :
    CatFamily.productHom (show toCatFamily X ⟶ toCatFamily (single (X.2 i)) from
        (memberHom X i).1) =
      piSSetProj (X := (toCatFamily X).member) i ≫
        piSSetLift (X := (toCatFamily (single (X.2 i))).member) fun _ => 𝟙 _ := by
  refine piSSet_hom_ext fun k => ?_
  refine (piSSetLift_proj _ k).trans ?_
  refine (congrArg (_ ≫ ·) (CatFamily.operation_homMk (X := toCatFamily X)
    (Y := toCatFamily (single (X.2 i))) (keepIndex i) _ k)).trans ?_
  rfl

/-- An edge over `ρ^i` that is coCartesian gives a projection followed by an equivalence. -/
theorem exists_isEquivalence_of_rho {x y : PrLTensor.{w, u} _⦋0⦌} (e : Edge x y)
    (he : IsCoCartesianEdge proj.{w, u} e.edge) {n : ℕ} (i : Fin n)
    (hp : proj.{w, u}.app _ e.edge = (NFin.rho.{u + 1} n i).edge)
    (j : Fin (vertexFamily x).1) (hj : (j : ℕ) = (i : ℕ)) :
    ∃ E : (toCatFamily (vertexFamily x)).member j ⟶ (CatInfty.obj (toCatInfty.app _ y)).obj,
      IsEquivalence E ∧ AreNaturallyEquivalent (CatInfty.functor (e.map toCatInfty)).hom
        (piSSetProj (X := (toCatFamily (vertexFamily x)).member) j ≫ E) := by
  obtain ⟨s, rfl, rfl⟩ := e
  obtain ⟨X, Y, f, rfl⟩ := exists_eq_homEdge s
  obtain ⟨n', C⟩ := X
  obtain rfl : n' = n := congrArg (fun z : ComposableArrows FinPtd.{u + 1} 1 => (z.obj 0).card)
    ((proj_app_edge_ofNerve f).symm.trans hp)
  obtain rfl : j = i := Fin.ext hj
  let X : PresentableFamily.subcategory.{w, u}.Obj := ⟨n', C⟩
  let e₀ : Edge (X := PrLTensor.{w, u}) (PrLTensor.{w, u}.δ 1 (homEdge f))
      (PrLTensor.{w, u}.δ 0 (homEdge (memberHom X j))) :=
    Edge.mk (homEdge (memberHom X j)) ((δ_one_homEdge _).trans (δ_one_homEdge f).symm) rfl
  obtain ⟨_, s, -, hs, hiso⟩ := IsCoCartesianEdge.exists_comparison (p := proj.{w, u})
    (e := e₀)
    (isCoCartesianEdge_of_isUniversalHom _ (isUniversalHom_memberHom X j))
    (e₁ := Edge.mk (homEdge f) rfl rfl) he
    ((proj_app_memberHom X (m := n') rfl j).trans hp.symm)
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff e₀ s _).2 hs
  have hs' : IsInvertibleEdge (s.map toCatInfty) :=
    ((isInvertibleEdge_iff_edge s).2 ((SSet.isInvertibleEdge_iff_isIso_homMk s).2 hiso)).map
      toCatInfty
  let δ : (C j).carrier ⟶ piSSet (toCatFamily (single (C j))).member :=
    piSSetLift fun _ => 𝟙 _
  have : IsIso δ := ⟨piSSetProj (0 : Fin 1), piSSetLift_proj _ _, piSSet_hom_ext fun k => by
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl⟩
  refine ⟨δ ≫ (CatInfty.functor (s.map toCatInfty)).hom,
    (isEquivalence_of_isIso δ).comp (CatTransfer.isEquivalence_functor hs'), ?_⟩
  have hc := CatTransfer.areNaturallyEquivalent_functor_compStruct (c.map toCatInfty)
  have key : (CatInfty.functor (e₀.map toCatInfty)).hom ≫
      (CatInfty.functor (s.map toCatInfty)).hom =
        piSSetProj (X := (toCatFamily X).member) j ≫ δ ≫
          (CatInfty.functor (s.map toCatInfty)).hom :=
    (congrArg (· ≫ (CatInfty.functor (s.map toCatInfty)).hom)
      ((mapOf_toCatInfty_homEdge (memberHom X j)).trans (productHom_memberHom X j))).trans
        (Category.assoc (piSSetProj (X := (toCatFamily X).member) j) δ _)
  exact key ▸ hc

/-- The functor at an edge over the fold map preserves small colimits separately in each
variable. -/
theorem preservesColimitsSeparately_of_fold {x y : PrLTensor.{w, u} _⦋0⦌} (e : Edge x y)
    {n : ℕ}
    (hp : proj.{w, u}.app (op ⦋1⦌) e.edge = (NFin.fold.{u + 1} n).edge) :
    PreservesColimitsSeparately.{w} (X := (toCatFamily (vertexFamily x)).member)
      (CatInfty.functor (e.map toCatInfty)).hom := by
  obtain ⟨s, rfl, rfl⟩ := e
  obtain ⟨⟨n', C⟩, ⟨m', D⟩, ⟨f, hf⟩, rfl⟩ := exists_eq_homEdge s
  have h := (proj_app_edge_ofNerve _).symm.trans hp
  obtain rfl : n' = n := congrArg (fun z : ComposableArrows FinPtd.{u + 1} 1 => (z.obj 0).card) h
  obtain rfl : m' = 1 := congrArg (fun z : ComposableArrows FinPtd.{u + 1} 1 => (z.obj 1).card) h
  have hidx : ∀ q : Fin n', CatFamily.index f q = some (0 : Fin 1) := fun q =>
    congrFun (show (CatFamily.index f : FinPtd.of.{u + 1} n' ⟶ FinPtd.of 1) =
        FinPtd.fold.{u + 1} n' from
      Arrow.mk_injective (T := FinPtd.{u + 1}) _ _
        (congrArg (fun z : ComposableArrows FinPtd.{u + 1} 1 => Arrow.mk z.hom) h)) q
  have hml : IsMultilinear.{w} f := by
    have := hf (𝟙 _)
    simp only [op_id, CategoryTheory.Functor.map_id, Set.mem_ofPred_eq] at this
    exact (congrArg IsMultilinear.{w}
      ((homEquiv' (toCatFamily ⟨n', C⟩) (toCatFamily ⟨1, D⟩)).symm_apply_apply f)).mp this
  intro i x
  let δ : (D 0).carrier ⟶ piSSet (toCatFamily ⟨1, D⟩).member :=
    piSSetLift fun k =>
      eqToHom (congrArg (fun l => (D l).carrier) (Subsingleton.elim (0 : Fin 1) k))
  have : IsIso δ := ⟨piSSetProj (0 : Fin 1), piSSetLift_proj _ _, piSSet_hom_ext fun k => by
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl⟩
  have key : piSSetInsert i x ≫
      (CatInfty.functor ((Edge.mk (homEdge ⟨f, hf⟩) rfl rfl).map toCatInfty)).hom =
        (piSSetInsert (X := fun q : {q : Fin n' // CatFamily.index f q = some (0 : Fin 1)} =>
          (toCatFamily ⟨n', C⟩).member q.1) ⟨i, hidx i⟩
            (fun q hq => x q.1 fun he => hq (Subtype.ext he)) ≫
          CatFamily.operation f (0 : Fin 1)) ≫ δ := by
    refine (congrArg (piSSetInsert i x ≫ ·) (mapOf_toCatInfty_homEdge ⟨f, hf⟩)).trans ?_
    refine piSSet_hom_ext fun k => ?_
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact congrArg (· ≫ CatFamily.operation f (0 : Fin 1)) (piSSetInsert_comp_reindex
      (X := (toCatFamily ⟨n', C⟩).member) (fun q : {q : Fin n' //
        CatFamily.index f q = some (0 : Fin 1)} => q.1) Subtype.val_injective ⟨i, hidx i⟩ x)
  exact (congrArg SSet.PreservesSmallColimits.{w} key).mpr
    (PresentableObj.preservesSmallColimits_comp (hml (0 : Fin 1) _ _)
      (isEquivalence_of_isIso δ).preservesSmallColimits)

/-- The pairing of two members of a family of two. -/
theorem exists_pairing_preservesColimitsInEachVariable {k : ℕ} (hk : k = 2)
    (X : Fin k → SSet.{u}) {T : SSet.{u}} (φ : piSSet X ⟶ T)
    (hφ : PreservesColimitsSeparately.{w} φ) :
    ∃ j : X (Fin.cast hk.symm 0) ⊗ X (Fin.cast hk.symm 1) ⟶ piSSet X,
      j ≫ piSSetProj (Fin.cast hk.symm 0) = fst _ _ ∧
      j ≫ piSSetProj (Fin.cast hk.symm 1) = snd _ _ ∧
      PreservesColimitsInEachVariable.{w} (j ≫ φ) := by
  subst hk
  let j : X 0 ⊗ X 1 ⟶ piSSet X := piSSetLift fun l => match l with
    | 0 => fst _ _
    | 1 => snd _ _
  refine ⟨j, rfl, rfl, fun (y : (X 1) _⦋0⦌) => ?_, fun (y : (X 0) _⦋0⦌) => ?_⟩
  · let x : ∀ l, l ≠ (0 : Fin 2) → (X l) _⦋0⦌ := fun l h => match l, h with
      | 0, h => absurd rfl h
      | 1, _ => y
    have e : lift (𝟙 (X 0)) (SSet.const y) ≫ j = piSSetInsert 0 x := by
      refine piSSet_hom_ext fun l => ?_
      obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
      · exact (lift_fst (𝟙 (X 0)) (SSet.const y)).trans (piSSetInsert_proj_self 0 x).symm
      · exact (lift_snd (𝟙 (X 0)) (SSet.const y)).trans
          (piSSetInsert_proj_of_ne 0 x (i' := 1) (by decide)).symm
    change SSet.PreservesSmallColimits.{w} (lift (𝟙 (X 0)) (SSet.const y) ≫ j ≫ φ)
    rw [← Category.assoc, e]
    exact hφ 0 x
  · let x : ∀ l, l ≠ (1 : Fin 2) → (X l) _⦋0⦌ := fun l h => match l, h with
      | 0, _ => y
      | 1, h => absurd rfl h
    have e : lift (SSet.const y) (𝟙 (X 1)) ≫ j = piSSetInsert 1 x := by
      refine piSSet_hom_ext fun l => ?_
      obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
      · exact (lift_fst (SSet.const y) (𝟙 (X 1))).trans
          (piSSetInsert_proj_of_ne 1 x (i' := 0) (by decide)).symm
      · exact (lift_snd (SSet.const y) (𝟙 (X 1))).trans (piSSetInsert_proj_self 1 x).symm
    change SSet.PreservesSmallColimits.{w} (lift (SSet.const y) (𝟙 (X 1)) ≫ j ≫ φ)
    rw [← Category.assoc, e]
    exact hφ 1 x

variable (A : NFin.{u + 1} ⟶ PrLTensor.{w, u})

/-- The edge of the operad that a map sends an edge of `N(Fin_*)` of the smaller universe to. -/
abbrev valueEdge {s t : NFin.{u} _⦋0⦌} (a : Edge s t) :
    Edge (A.app (op ⦋0⦌) (NFin.ofULift.app (op ⦋0⦌) ⟨s⟩))
      (A.app (op ⦋0⦌) (NFin.ofULift.app (op ⦋0⦌) ⟨t⟩)) :=
  ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj NFin.{u}) (ULift.up a.edge)
    (congrArg ULift.up a.src_eq) (congrArg ULift.up a.tgt_eq)).map NFin.ofULift).map A

variable {A}

/-- The lift of `ρ^i` is `ρ^i`. -/
theorem ofULift_rho (n : ℕ) (i : Fin n) :
    NFin.ofULift.app (op ⦋1⦌) ⟨(NFin.rho.{u} n i).edge⟩ = (NFin.rho.{u + 1} n i).edge :=
  ComposableArrows.ext₁ rfl rfl (by
    change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The lift of the fold map is the fold map. -/
theorem ofULift_fold (n : ℕ) :
    NFin.ofULift.app (op ⦋1⦌) ⟨(NFin.fold.{u} n).edge⟩ = (NFin.fold.{u + 1} n).edge :=
  ComposableArrows.ext₁ rfl rfl (by
    change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- A section lies over the edge that it is given. -/
theorem proj_valueEdge (hA : A ≫ proj = 𝟙 _) {s t : NFin.{u} _⦋0⦌} (a : Edge s t) :
    proj.{w, u}.app (op ⦋1⦌) (valueEdge A a).edge =
      NFin.ofULift.app (op ⦋1⦌) ⟨a.edge⟩ :=
  ConcreteCategory.congr_hom (congr_app hA (op ⦋1⦌)) _

/-- The number of members at the source of an edge out of `{*, 1, …, n}`. -/
theorem card_family_pt (hA : A ≫ proj = 𝟙 _) (n : ℕ) :
    (vertexFamily (A.app (op ⦋0⦌) (NFin.ofULift.app (op ⦋0⦌) ⟨NFin.pt.{u} n⟩))).1 = n :=
  card_members hA n

variable (hA : IsOperadMap (𝟙 NFin.{u + 1}) PrLTensor.proj.{w, u} A)

include hA

/-- At `ρ^i` the diagram of an algebra gives the projection to a member followed by an
equivalence. -/
theorem exists_isEquivalence_diagramFunctor_rho (n : ℕ) (i : Fin n) :
    ∃ E : (toCatFamily (vertexFamily
          (A.app (op ⦋0⦌) (NFin.ofULift.app (op ⦋0⦌) ⟨NFin.pt.{u} n⟩)))).member
          (Fin.cast (card_family_pt hA.1 n).symm i) ⟶
        (CatInfty.obj ((diagram A).app (op ⦋0⦌) ⟨NFin.pt.{u} 1⟩)).obj,
      IsEquivalence E ∧ AreNaturallyEquivalent (diagramFunctor A (NFin.rho.{u} n i))
        (piSSetProj (X := (toCatFamily (vertexFamily
          (A.app (op ⦋0⦌) (NFin.ofULift.app (op ⦋0⦌) ⟨NFin.pt.{u} n⟩)))).member)
          (Fin.cast (card_family_pt hA.1 n).symm i) ≫ E) := by
  have hc := (hA.2 (NFin.ofULift.app (op ⦋1⦌) ⟨(NFin.rho.{u} n i).edge⟩)
    ⟨(ofULift_rho n i).symm ▸ NFin.isInertEdge_rho n i, isCoCartesianEdge_id _⟩).2
  exact exists_isEquivalence_of_rho (valueEdge A (NFin.rho.{u} n i)) hc i
    ((proj_valueEdge hA.1 _).trans (ofULift_rho n i)) _ rfl

variable (A)

/-- **The Segal condition.** For an algebra in `Pr^{L,⊗}` over `N(Fin_*)` the functors at the
`ρ^i` exhibit the value at `{*, 1, …, n}` as the product of copies of the value at `{*, 1}`. -/
theorem isEquivalence_pi_diagramFunctor_rho (n : ℕ) :
    IsEquivalence (Limits.Pi.lift fun i => diagramFunctor A (NFin.rho.{u} n i)) := by
  let F := toCatFamily
    (vertexFamily (A.app (op ⦋0⦌) (NFin.ofULift.app (op ⦋0⦌) ⟨NFin.pt.{u} n⟩)))
  let c : Fin n ≃ Fin F.card := finCongr (card_family_pt hA.1 n).symm
  choose E hE hF using exists_isEquivalence_diagramFunctor_rho hA n
  let p : ∀ i, piSSet F.member ⟶ F.member (c i) := fun i => piSSetProj (c i)
  have : Quasicategory (piSSet F.member) := inferInstance
  have : IsIso (Pi.lift p) := isIso_pi_lift_of_bijective _ _
    (fun d x y h => funext fun j => by
      obtain ⟨i, rfl⟩ := c.surjective j
      exact h i)
    (fun d z => ⟨Equiv.piCongrLeft (fun l => (F.member l).obj d) c z, fun i =>
      Equiv.piCongrLeft_apply_apply (fun l => (F.member l).obj d) c z i⟩)
  have e : Pi.lift p ≫ (Pi.lift fun i => Pi.π (fun i => F.member (c i)) i ≫ E i) =
      Pi.lift fun i => p i ≫ E i := Pi.hom_ext _ _ fun i => by
    rw [Category.assoc, Pi.lift_π, Pi.lift_π]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ E i) (Pi.lift_π p i))
  have : ∀ i : Fin n,
      Quasicategory (CatInfty.obj ((diagram A).app (op ⦋0⦌) ⟨NFin.pt.{u} 1⟩)).obj :=
    fun _ => (CatInfty.obj _).property
  exact ((e ▸ (isEquivalence_of_isIso (Pi.lift p)).comp
    (isEquivalence_pi_map E hE))).of_areNaturallyEquivalent
      (AreNaturallyEquivalent.pi_lift hF).symm

/-- **The tensor product preserves colimits in each variable.** A functor of two variables that
turns the functors at the two `ρ^i` into that at the fold map preserves small colimits in each
variable. -/
theorem preservesColimitsInEachVariable_of_diagramFunctor
    (m : (CatInfty.obj ((diagram A).app (op ⦋0⦌) ⟨NFin.pt.{u} 1⟩)).obj ⊗
        (CatInfty.obj ((diagram A).app (op ⦋0⦌) ⟨NFin.pt.{u} 1⟩)).obj ⟶
      (CatInfty.obj ((diagram A).app (op ⦋0⦌) ⟨NFin.pt.{u} 1⟩)).obj)
    (h : AreNaturallyEquivalent
      (lift (diagramFunctor A (NFin.rho.{u} 2 0)) (diagramFunctor A (NFin.rho.{u} 2 1)) ≫ m)
      (diagramFunctor A (NFin.fold.{u} 2))) :
    PreservesColimitsInEachVariable.{w} m := by
  let V := (CatInfty.obj ((diagram A).app (op ⦋0⦌) ⟨NFin.pt.{u} 1⟩)).obj
  have : Quasicategory V := (CatInfty.obj _).property
  let x := A.app (op ⦋0⦌) (NFin.ofULift.app (op ⦋0⦌) ⟨NFin.pt.{u} 2⟩)
  let X := (toCatFamily (vertexFamily x)).member
  obtain ⟨E₀, hE₀, h₀⟩ := exists_isEquivalence_diagramFunctor_rho hA 2 0
  obtain ⟨E₁, hE₁, h₁⟩ := exists_isEquivalence_diagramFunctor_rho hA 2 1
  obtain ⟨j, j₀, j₁, hP⟩ :=
    exists_pairing_preservesColimitsInEachVariable (card_family_pt hA.1 2) X _
      (preservesColimitsSeparately_of_fold (valueEdge A (NFin.fold.{u} 2))
        ((proj_valueEdge hA.1 _).trans (ofULift_fold 2)))
  have hV : IsPresentable.{w} V :=
    hE₀.isPresentable_iff.1
      ((vertexFamily x).2 (Fin.cast (card_family_pt hA.1 2).symm 0)).isPresentable
  -- along the two equivalences the functor of two variables is the operation at the fold map
  have hm : AreNaturallyEquivalent ((E₀ ⊗ₘ E₁) ≫ m)
      (j ≫ diagramFunctor A (NFin.fold.{u} 2)) := by
    refine AreNaturallyEquivalent.trans ?_ (h.comp_left j)
    refine AreNaturallyEquivalent.symm ?_
    have e := ((h₀.comp_left j).prod_lift (h₁.comp_left j)).comp_right m
    have p₀ := (Category.assoc j _ E₀).symm.trans (congrArg (· ≫ E₀) j₀)
    have p₁ := (Category.assoc j _ E₁).symm.trans (congrArg (· ≫ E₁) j₁)
    have l := ((congrArg₂ lift p₀ p₁).trans (lift_fst_comp_snd_comp E₀ E₁))
    have r : j ≫
        lift (diagramFunctor A (NFin.rho.{u} 2 0)) (diagramFunctor A (NFin.rho.{u} 2 1)) ≫ m =
          lift (j ≫ diagramFunctor A (NFin.rho.{u} 2 0))
            (j ≫ diagramFunctor A (NFin.rho.{u} 2 1)) ≫ m :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m) (comp_lift _ _ _))
    exact r ▸ l ▸ e
  obtain ⟨q₀, _, G₀, a₀, b₀⟩ := id hE₀
  obtain ⟨q₁, _, G₁, a₁, b₁⟩ := id hE₁
  have hG₀ : IsEquivalence G₀ := ⟨inferInstance, q₀, E₀, b₀.symm, a₀.symm⟩
  have hG₁ : IsEquivalence G₁ := ⟨inferInstance, q₁, E₁, b₁.symm, a₁.symm⟩
  have hG : AreNaturallyEquivalent ((G₀ ⊗ₘ G₁) ≫ (E₀ ⊗ₘ E₁) ≫ m) m := by
    have e := ((b₀.comp_left (fst V V)).prod_lift (b₁.comp_left (snd V V))).comp_right m
    rw [Category.comp_id, Category.comp_id] at e
    exact e
  refine PreservesColimitsInEachVariable.of_areNaturallyEquivalent
    (fun _ hK => hV.hasColimitsOfShape hK) ?_
    (((hm.comp_left (G₀ ⊗ₘ G₁))).symm.trans hG)
  rw [MonoidalCategory.tensorHom_def, Category.assoc]
  exact (hP.whiskerLeft_comp hG₁.preservesSmallColimits).whiskerRight_comp
    hG₀.preservesSmallColimits

end InfinityCat.PrLTensor

import Canon.Lemmas.InfinityCat.CatColimits.CoconeOfMap
import Canon.Lemmas.InfinityCat.CatColimits.ElementsRestriction
import Canon.Lemmas.InfinityCat.CatElements.StrictDiagrams
import Canon.Lemmas.InfinityCat.CatElements.TransportMaps
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopicDiagrams
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.RelativeNerveConeAdjoint
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance
import Mathlib.CategoryTheory.Join.Basic

/-!
# Retractions of strict cones of infinity-categories

A strict cone of infinity-categories with an equivalence from its apex to `T` gives a map from its
elements to `T` that inverts transport.  If the transports of the diagram below the cone to a
fibration `q` lift to one over it on which a map to `T` is the map of the cone, then on the
elements of the diagram the retraction is the classifying map followed by any map to `T` that
agrees with that one.

## Main definitions and results

* `FieldTheoryResults.SurfaceTFT.toApex`, `FieldTheoryResults.SurfaceTFT.coneAction`
* `FieldTheoryResults.SurfaceTFT.exists_coneRetraction`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {I : Type u} [Category.{0} I]

/-- The map of an object of a cone to the apex. -/
def toApex (x : Join I (Fin 1)) : x ⟶ Join.right 0 :=
  match x with
  | Join.left i => Join.edge i 0
  | Join.right j => eqToHom (congrArg Join.right (Subsingleton.elim (α := Fin 1) j 0))

/-- There is one map of an object to the apex. -/
theorem hom_apex_ext {x : Join I (Fin 1)} (f g : x ⟶ Join.right 0) : f = g := by
  rcases x with i | j
  · exact Subsingleton.elim f g
  · obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    exact congrArg ULift.up (Subsingleton.elim f g)

variable (G : Join I (Fin 1) ⥤ CatObj.{u}) {T : SSet.{u}}
  (e : (G.obj (Join.right 0)).carrier ⟶ T)

/-- The functor of a value to the target of the cone. -/
abbrev coneLeg (x : Join I (Fin 1)) : (G.obj x).carrier ⟶ T :=
  (show (G.obj x).carrier ⟶ (G.obj (Join.right 0)).carrier from G.map (toApex x)) ≫ e

/-- The legs are natural. -/
theorem map_coneLeg {x y : Join I (Fin 1)} (f : x ⟶ y) :
    (show (G.obj x).carrier ⟶ (G.obj y).carrier from G.map f) ≫ coneLeg G e y =
      coneLeg G e x := by
  rw [coneLeg, coneLeg, ← Category.assoc]
  exact congrArg (· ≫ e) ((G.map_comp f (toApex y)).symm.trans
    (congrArg G.map (hom_apex_ext _ _)))

/-- The action of the values of a cone on its shape: the legs. -/
def coneAction (x : Join I (Fin 1)) :
    (G.obj x).carrier ⊗ nerve (Under x) ⟶ T ⊗ nerve (Join I (Fin 1)) :=
  lift (fst _ _ ≫ coneLeg G e x) (snd _ _ ≫ nerveMap (Under.forget x))

/-- The action lies over the shape. -/
theorem coneAction_snd (x : Join I (Fin 1)) :
    coneAction G e x ≫ snd _ _ = snd _ _ ≫ nerveMap (Under.forget x) :=
  lift_snd _ _

/-- The action is natural. -/
theorem coneAction_map {x y : Join I (Fin 1)} (f : x ⟶ y) :
    (show (G.obj x).carrier ⟶ (G.obj y).carrier from G.map f) ▷ nerve (Under y) ≫
        coneAction G e y =
      (G.obj x).carrier ◁ nerveMap (Under.map f) ≫ coneAction G e x := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [coneAction, Category.assoc, lift_fst, whiskerRight_fst_assoc,
      whiskerLeft_fst_assoc, map_coneLeg]
  · simp only [coneAction, Category.assoc, lift_snd, whiskerRight_snd_assoc,
      whiskerLeft_snd_assoc]
    rfl

variable {X X' : SSet.{u}} {q : X ⟶ nerve I} {pr : X' ⟶ X}
  (τ' : ∀ i : I, ((Join.inclLeft I (Fin 1) ⋙ G).obj i).carrier ⊗ nerve (Under i) ⟶ X')
  (hτq : ∀ i, τ' i ≫ pr ≫ q = snd _ _ ≫ nerveMap (Under.forget i))
  (hτ : ∀ {i j : I} (f : i ⟶ j),
    (show ((Join.inclLeft I (Fin 1) ⋙ G).obj i).carrier ⟶
        ((Join.inclLeft I (Fin 1) ⋙ G).obj j).carrier from
        (Join.inclLeft I (Fin 1) ⋙ G).map f) ▷ nerve (Under j) ≫ τ' j =
      ((Join.inclLeft I (Fin 1) ⋙ G).obj i).carrier ◁ nerveMap (Under.map f) ≫ τ' i)

/-- The transports of the diagram below a cone given by lifted actions. -/
abbrev baseTransports :
    DiagramTransports (strictDiagram (Join.inclLeft I (Fin 1) ⋙ G)) q :=
  strictTransports (fun i => τ' i ≫ pr) (fun i => (Category.assoc _ _ _).trans (hτq i))
    (fun {_ _} f => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pr) (hτ f)).trans (Category.assoc _ _ _)))

/-- **The retraction of a strict cone**, and its restriction to the diagram below it. -/
theorem exists_coneRetraction [Quasicategory T] (he : InfinityCat.IsEquivalence e)
    [InnerFibration q] [InnerFibration (pr ≫ q)] (v : X' ⟶ T)
    (hv : ∀ i, τ' i ≫ v = fst _ _ ≫ coneLeg G e (Join.left i)) {Q : X ⟶ T}
    (hQ : AreNaturallyEquivalent (pr ≫ Q) v) :
    ∃ R : catElements (strictDiagram G) ⟶ T, InvertsTransport (strictDiagram G) R ∧
      InfinityCat.IsEquivalence (catElements.inclusion (strictDiagram G)
        (nerveEquiv.symm (Join.right 0) : (nerve (Join I (Fin 1)) : SSet.{u}) _⦋0⦌) ≫ R) ∧
      AreNaturallyEquivalent
        (elementsPull CatObj.forget (nerveMap (Join.inclLeft I (Fin 1))) (strictDiagram G) ≫ R)
        ((baseTransports G τ' hτq hτ).toFibration ≫ Q) := by
  let J : SSet.{u} := nerve (Join I (Fin 1))
  let N : SSet.{u} := nerve I
  let r : N ⟶ J := nerveMap (Join.inclLeft I (Fin 1))
  have : InnerFibration (snd T J) := innerFibration_snd T J
  have : InnerFibration (snd T N) := innerFibration_snd T N
  let Tc : DiagramTransports (strictDiagram G) (snd T J) :=
    strictTransports (coneAction G e) (coneAction_snd G e) (coneAction_map G e)
  let R := Tc.toFibration ≫ fst T J
  have hinv : InvertsTransport (strictDiagram G) R := fun c hc => by
    refine isInvertibleEdge_fst_of_isCoCartesianEdge ?_
    exact Tc.isCoCartesianEdge_toFibration (isCoCartesianFibration_snd T J)
      (fun b c x I hx => isCoCartesianEdge_snd_of_invertible
        (hx.elim fun Iv => ⟨(Iv.map (coneLeg G e _)).ofEq rfl⟩))
      ((isCoCartesianEdge_iff_isTransportEdge (strictDiagram G)).2 hc)
  have hapex : InfinityCat.IsEquivalence (catElements.inclusion (strictDiagram G)
      (nerveEquiv.symm (Join.right 0) : J _⦋0⦌) ≫ R) := by
    have h := ((Tc.areNaturallyEquivalentOver_inclusion_toFibration
      (nerveEquiv.symm (Join.right 0) : J _⦋0⦌)).areNaturallyEquivalent).comp_right (fst T J)
    have hv₀ : Tc.vertexMap (nerveEquiv.symm (Join.right 0) : J _⦋0⦌) ≫ fst T J = e := by
      refine (congrArg (· ≫ fst T J) (vertexMap_strictTransports _ _ _ _)).trans ?_
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_fst _ _))).trans ?_
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ coneLeg G e (Join.right 0)) (lift_fst _ _))).trans ?_
      refine (Category.id_comp _).trans (Eq.trans ?_ (Category.id_comp e))
      exact congrArg (· ≫ e) ((congrArg G.map (hom_apex_ext _ (𝟙 _))).trans (G.map_id _))
    refine he.of_areNaturallyEquivalent ?_
    exact Eq.subst (motive := fun m => AreNaturallyEquivalent e m) (Category.assoc _ _ _)
      (Eq.subst (motive := fun m => AreNaturallyEquivalent m _) hv₀ h)
  refine ⟨R, hinv, hapex, ?_⟩
  -- the transports below the cone
  let Tb : DiagramTransports (strictDiagram (Join.inclLeft I (Fin 1) ⋙ G)) (snd T N) :=
    strictTransports (fun i => lift (fst _ _ ≫ coneLeg G e (Join.left i))
      (snd _ _ ≫ nerveMap (Under.forget i))) (fun i => lift_snd _ _) (fun {i j} f => by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst]
        exact congrArg (fst _ _ ≫ ·) (map_coneLeg G e ((Join.inclLeft I (Fin 1)).map f))
      · simp only [Category.assoc, lift_snd, whiskerRight_snd_assoc, whiskerLeft_snd_assoc]
        rfl)
  let Tl : DiagramTransports (strictDiagram (Join.inclLeft I (Fin 1) ⋙ G)) (pr ≫ q) :=
    strictTransports τ' hτq hτ
  have h₁ := (Tc.areNaturallyEquivalentOver_toFibration_comp (r := r) Tb (T ◁ r)
    (whiskerLeft_snd _ _) fun {_} b c {_} x I => Prod.ext rfl rfl).areNaturallyEquivalent.comp_right
      (fst T J)
  have hl : ∀ i, τ' i ≫ lift v (pr ≫ q) = lift (fst _ _ ≫ coneLeg G e (Join.left i))
      (snd _ _ ≫ nerveMap (Under.forget i)) := fun i => CartesianMonoidalCategory.hom_ext _ _
    ((Category.assoc _ _ _).trans ((congrArg (τ' i ≫ ·) (lift_fst _ _)).trans
      ((hv i).trans (lift_fst _ _).symm)))
    ((Category.assoc _ _ _).trans ((congrArg (τ' i ≫ ·) (lift_snd _ _)).trans
      ((hτq i).trans (lift_snd _ _).symm)))
  have h₂ := (Tb.areNaturallyEquivalentOver_toFibration_comp (r := 𝟙 N) Tl
    (lift v (pr ≫ q)) ((lift_snd _ _).trans (Category.comp_id _).symm) fun {_} b c {_} x I =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (hl _) _) _).areNaturallyEquivalent.comp_right
        (fst T N)
  have h₃ := ((baseTransports G τ' hτq hτ).areNaturallyEquivalentOver_toFibration_comp (r := 𝟙 N)
    Tl pr (Category.comp_id _).symm fun {_} b c {_} x I => rfl).areNaturallyEquivalent.comp_right Q
  simp only [Category.assoc, lift_fst, whiskerLeft_fst] at h₁ h₂ h₃
  exact (h₁.symm.trans (h₂.symm.trans ((hQ.symm.comp_left Tl.toFibration).trans h₃)))

end FieldTheoryResults.SurfaceTFT

end

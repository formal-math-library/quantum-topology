import Canon.AlgebraicTopology.Quasicategory.CommMon.GroupCompletion
import Canon.AlgebraicTopology.Quasicategory.CommMon.GroupCompletion.CompletionFunctor
import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.AlgebraicTopology.Quasicategory.AlgebraicTheory
import Canon.AlgebraicTopology.KTheory.Waldhausen.Basic
import Canon.AlgebraicTopology.KTheory.SAlgebra.Waldhausen
import Canon.InfinityCat.ClassifyingFibration


universe w u v

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial

noncomputable section

set_option hygiene false in
local notation "N(Fin∗)" => nerve (AsSmall.{w} FinBasedSet.Skel)

namespace ComplementaryLemmas

/-- The functor `⟨n⟩ ↦ T⟨n⟩` that a symmetric monoidal ∞-category `T` is, with values in the
simplicial category of ∞-categories. -/
def symmMonFunctor (T : SSet.SymmMonQCat.{w}) : FinBasedSet.Skel ⥤ InfinityCat.CatObj.{w} where
  obj n := (⟨T.obj.obj n, T.property.quasicategory n⟩ : SSet.QCat.{w})
  map f := T.obj.map f
  map_id := T.obj.map_id
  map_comp := T.obj.map_comp

/-- The diagram `N(Fin∗) ⟶ Cat∞` of a symmetric monoidal ∞-category `T`: a chain of maps of finite
pointed sets goes to the chain of its images under `T`. -/
def symmMonDiagram (T : SSet.SymmMonQCat.{w}) :
    SSet.uliftFunctor.{w + 1, w}.obj N(Fin∗) ⟶ InfinityCat.CatInfty.{w} where
  app d := TypeCat.ofHom fun x => CoherentNerve.ofOrderFunctor (CoherentNerve.down.{w} d.unop.len ⋙
    ((x.down : ComposableArrows (AsSmall.{w} FinBasedSet.Skel) d.unop.len) ⋙ AsSmall.down ⋙
      symmMonFunctor T))
  naturality d _ g := ConcreteCategory.hom_ext _ _ fun x =>
    CoherentNerve.ofOrderFunctor_comp g.unop.toOrderHom.uliftMap (CoherentNerve.down.{w} d.unop.len ⋙
      ((x.down : ComposableArrows (AsSmall.{w} FinBasedSet.Skel) d.unop.len) ⋙ AsSmall.down ⋙
        symmMonFunctor T))

end ComplementaryLemmas

namespace SSet

variable {O E : SSet.{w}}

def IsInertOperadEdge (p : E ⟶ N(Fin∗)) (e : E _⦋1⦌) : Prop :=
  IsInertEdge (p.app _ e) ∧ IsCocartesianEdge p e

def operadAlgebraObjects (o : O ⟶ N(Fin∗)) (p : E ⟶ N(Fin∗)) :
    (fiber ((ihom O).map p) (diagramVertex o)).Subcomplex :=
  fullSubcomplex _ fun v => ∀ e, IsInertOperadEdge o e → IsInertOperadEdge p
    ((homOfVertex ((pullback.fst ((ihom O).map p) (const (X := Δ[0]) (diagramVertex o))).app
      (op ⦋0⦌) v)).app _ e)

abbrev finSkelVertex (n : FinBasedSet.Skel) : N(Fin∗) _⦋0⦌ := nerveEquiv.symm (AsSmall.up.obj n)

/-- An *unstraightening* of a symmetric monoidal ∞-category `T`, given as a functor from finite
pointed sets to ∞-categories: a coCartesian fibration over `N(Fin∗)` that is classified by `T`.
So its total space is an ∞-category, its fibre over `⟨n⟩` is equivalent to `T⟨n⟩`, and a pointed
map acts on the fibres as it does on the values of `T`, coherently for all chains of pointed maps.
It is the ∞-operad whose algebras are the algebras in `T`. -/
structure SymmMonQCat.Unstraightening (T : SymmMonQCat.{w}) where
  /-- The total space. -/
  total : SSet.{w}
  /-- The projection to the nerve of the category of finite pointed sets. -/
  proj : total ⟶ N(Fin∗)
  /-- The comparison map from the elements of the values of `T`. -/
  comparison : InfinityCat.catElements (ComplementaryLemmas.symmMonDiagram T) ⟶ total
  /-- The projection is a coCartesian fibration, and the comparison map is an equivalence over
  `N(Fin∗)`. -/
  isClassifyingEquivalence :
    InfinityCat.IsClassifyingEquivalence (ComplementaryLemmas.symmMonDiagram T) proj comparison

variable {C : SymmMonQCat.{w}} {X : SSet.{w}}
  {e : C.obj.obj (show FinBasedSet.Skel from (1 : ℕ)) ⟶ X}

def SymmMonQCat.CommMonoidTensor.semiringObjects {free : X ⟶ (commMonoidObjects X : SSet.{w})}
    (M : C.CommMonoidTensor e free) (U : M.tensor.Unstraightening) (o : O ⟶ N(Fin∗)) :=
  operadAlgebraObjects o U.proj

def SymmMonQCat.CommGroupTensor.ringObjects {free : X ⟶ (commGroupObjects X : SSet.{w})}
    (G : C.CommGroupTensor e free) (U : G.tensor.Unstraightening) (o : O ⟶ N(Fin∗)) :=
  operadAlgebraObjects o U.proj

def ringSpectrumObjects [X.Quasicategory] [(stabilization X : SSet.{w}).Quasicategory]
    (S : StabilizationAdjunction X) (P : C.CanonicalStructure e S.sigmaInftyPlus.hom)
    (U : P.tensor.Unstraightening) (o : O ⟶ N(Fin∗)) :=
  operadAlgebraObjects o U.proj

end SSet

namespace FinBasedSet

def isoPlus (A : FinBasedSet) : plus (Nat.card {a : A.obj.X // a ≠ A.obj.point}) ≅ A :=
  haveI : Finite A.obj.X := A.property
  haveI := Classical.decEq A.obj.X
  ObjectProperty.isoMk _ (Pointed.Iso.mk
    ((Equiv.optionCongr (Finite.equivFin {a : A.obj.X // a ≠ A.obj.point}).symm).trans
      (Equiv.optionSubtypeNe A.obj.point)) rfl)

def toSkel : FinBasedSet ⥤ Skel :=
  haveI : (inducedFunctor plus : Skel ⥤ FinBasedSet).IsEquivalence :=
    { essSurj := ⟨fun A => ⟨_, ⟨isoPlus A⟩⟩⟩ }
  (inducedFunctor plus).inv

def keep (n : ℕ) (i : Fin n) : (show Skel from n) ⟶ (show Skel from n) :=
  InducedCategory.homMk (ObjectProperty.homMk
    ⟨fun x => x.bind fun j => if j = i then some j else none, rfl⟩)

def skelFromZero (n : ℕ) : (show Skel from (0 : ℕ)) ⟶ (show Skel from n) :=
  InducedCategory.homMk (ObjectProperty.homMk ⟨fun _ => none, rfl⟩)

end FinBasedSet

namespace SSet

def segalSpace (n : ℕ) : (FinBasedSet.Skel ⥤ SSet.{w}) ⥤ SSet.{w} :=
  (Functor.whiskeringLeft _ _ _).obj (FinBasedSet.sphere n ⋙ FinBasedSet.toSkel) ⋙
    Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj (Functor.diag SimplexCategoryᵒᵖ)

def IsHomotopyTruncated (m : ℕ) (K : SSet.{w}) : Prop :=
  ∀ j : ℕ, m + 2 ≤ j → ∀ f : (∂Δ[j] : SSet.{w}) ⟶ K, ∃ g : Δ[j] ⟶ K, (∂Δ[j]).ι ≫ g = f

def IsTruncatedEquivalence (m : ℕ) {X Y : SSet.{w}} (f : X ⟶ Y) : Prop :=
  ∀ (K : SSet.{w}) [KanComplex K], IsHomotopyTruncated m K →
    (∀ g : X ⟶ K, ∃ h : Y ⟶ K,
      Relation.EqvGen (fun a b : X ⟶ K ↦ Nonempty (Homotopy a b)) (f ≫ h) g) ∧
    ∀ h h' : Y ⟶ K, Relation.EqvGen (fun a b : X ⟶ K ↦ Nonempty (Homotopy a b)) (f ≫ h) (f ≫ h') →
      Relation.EqvGen (fun a b : Y ⟶ K ↦ Nonempty (Homotopy a b)) h h'

def gammaStableEquivalences : MorphismProperty (FinBasedSet.Skel ⥤ SSet.{w}) :=
  fun _ _ f => ∀ q : ℕ, ∃ N : ℕ, ∀ n, N ≤ n → IsTruncatedEquivalence (q + n) ((segalSpace n).map f)

def SymmMonQCat.kTheory (M : SymmMonQCat.{w}) : FinBasedSet.Skel ⥤ SSet.{w} :=
  M.obj ⋙ coreFunctor

def SymmMonQCat.kTheoryFunctor : SymmMonQCat.{w} ⥤ (FinBasedSet.Skel ⥤ SSet.{w}) :=
  ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj coreFunctor

end SSet

def SymmMonCat.kTheory (M : SymmMonCat.{u}) : FinBasedSet.Skel ⥤ SSet.{u} :=
  M.obj ⋙ nerveFunctor ⋙ SSet.coreFunctor

def SymmMonCat.kTheoryFunctor : SymmMonCat.{u} ⥤ (FinBasedSet.Skel ⥤ SSet.{u}) :=
  ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj (nerveFunctor ⋙ SSet.coreFunctor)

namespace CoordinateFree.LSmashStructure.SAlgebra

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
  {R : L.SAlgebra} (𝓜 : R.ModInfinityCategory)

def ModInfinityCategory.IsFGProjective (M : 𝓜.carrier _⦋0⦌) : Prop :=
  ∃ (n : ℕ) (F : 𝓜.carrier _⦋0⦌), SSet.IsCoproductPower 𝓜.carrier 𝓜.unit F n ∧
    ∃ (i : SSet.hoObj M ⟶ SSet.hoObj F) (r : SSet.hoObj F ⟶ SSet.hoObj M), i ≫ r = 𝟙 _

def ModInfinityCategory.projectiveModules : 𝓜.carrier.Subcomplex :=
  SSet.fullSubcomplex _ 𝓜.IsFGProjective

structure ModInfinityCategory.ProjSum where
  toSymmMonQCat : SSet.SymmMonQCat
  underlying : toSymmMonQCat.obj.obj (show FinBasedSet.Skel from (1 : ℕ)) ⟶ 𝓜.projectiveModules
  underlying_equiv (A : SSet) : (SSet.hoEHomMap A underlying).IsEquivalence
  unit_initial (u : (toSymmMonQCat.obj.obj (show FinBasedSet.Skel from (0 : ℕ))) _⦋0⦌) :
    SSet.IsHomInitial 𝓜.projectiveModules
      (underlying.app _ ((toSymmMonQCat.obj.map (FinBasedSet.skelFromZero 1)).app _ u))
  sum (z : (toSymmMonQCat.obj.obj (show FinBasedSet.Skel from (2 : ℕ))) _⦋0⦌) :
    let F := toSymmMonQCat.obj.map (FinBasedSet.fold 2) ≫ underlying ≫ 𝓜.projectiveModules.ι
    ∃ (ε₁ : SSet.Edge ((toSymmMonQCat.obj.map (FinBasedSet.keep 2 0)).app _ z) z)
      (ε₂ : SSet.Edge ((toSymmMonQCat.obj.map (FinBasedSet.keep 2 1)).app _ z) z),
      IsIso (SSet.Truncated.HomotopyCategory.homMk
        (ε₁.map (toSymmMonQCat.obj.map (FinBasedSet.rho 2 0))).toTruncated) ∧
      IsIso (SSet.Truncated.HomotopyCategory.homMk
        (ε₂.map (toSymmMonQCat.obj.map (FinBasedSet.rho 2 1))).toTruncated) ∧
      Nonempty (IsColimit (BinaryCofan.mk
        (SSet.Truncated.HomotopyCategory.homMk (ε₁.map F).toTruncated :
          SSet.hoObj (F.app _ ((toSymmMonQCat.obj.map (FinBasedSet.keep 2 0)).app _ z)) ⟶
            SSet.hoObj (F.app _ z))
        (SSet.Truncated.HomotopyCategory.homMk (ε₂.map F).toTruncated :
          SSet.hoObj (F.app _ ((toSymmMonQCat.obj.map (FinBasedSet.keep 2 1)).app _ z)) ⟶
            SSet.hoObj (F.app _ z))))

variable {𝓜} in
def ModInfinityCategory.kTheory (P : 𝓜.ProjSum) : FinBasedSet.Skel ⥤ SSet :=
  SSet.SymmMonQCat.kTheory P.toSymmMonQCat

end CoordinateFree.LSmashStructure.SAlgebra

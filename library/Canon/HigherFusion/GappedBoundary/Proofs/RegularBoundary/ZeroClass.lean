import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PinnedComposition
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowLifts
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TCReading
import Canon.FusionFieldTheory.Framed.Proofs.Labels
import Canon.Lemmas.HigherFusion.GappedBoundary.ZeroBimodule
import Canon.Lemmas.TensorCat.InducedFunctorExistence
import Canon.TensorCat.TC.Composite

/-!
# Zero 2-morphisms of a presentation

The classes of 2-morphisms of a presented 3-category of finite tensor categories which factor
through a zero bimodule functor.  A composite with a zero class, along a 1-morphism or along an
object, is zero, and a 2-morphism all of whose endomorphisms are identities is zero.

## Main results

* `HigherFusion.IsZeroClass`: zero classes, with `HigherFusion.IsZeroClass.isZero_obj`.
* `HigherFusion.IsZeroClass.of_trivial`: classes without endomorphisms.
* `HigherFusion.IsZeroClass.of_triangle`, `HigherFusion.IsZeroClass.horizontal`: composites.
-/

open CategoryTheory Limits Simplicial Opposite
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace TensorCat
open FusionFieldTheory FusionFieldTheory.Dualizable

noncomputable section

namespace HigherFusion

universe w

section Edges

open MonoidalCategory CartesianMonoidalCategory

variable {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 1)} (hX : IsCompleteNFoldSegal X)

/-- An edge with ends in the components of two objects is the component of a morphism between
them. -/
theorem exists_arrowClass_eq {x y : X.Obj} (e : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (h : ∀ i : Fin 2,
      SSet.π₀.mk ((X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) e) =
        SSet.π₀.mk (X.objZero (![x, y] i))) :
    ∃ φ : hoCat.mk x ⟶ hoCat.mk y, arrowClass hX φ = SSet.π₀.mk e := by
  let g : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) :=
    fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i
  obtain ⟨p, hp⟩ := exists_homSpace_point hX (x := x) (y := y) (K := zeroIndex n) e g fun i => by
    refine (π₀_mk_app_eq (X.map g.op) (h i)).trans (congrArg SSet.π₀.mk ?_)
    refine (congrArg (fun t => t.app (op ⦋0⦌) (![x, y] i))
      (X.map_comp (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op g.op)).symm.trans ?_
    rw [← op_comp, hom_zeroIndex_ext (g ≫ toZero _) (𝟙 _), op_id, X.map_id]
    rfl
  exact ⟨hoCat.homMk p, (arrowClass_homMk hX p).trans (congrArg SSet.π₀.mk hp)⟩

include hX in
/-- A triangle of witnesses exists over a triangle with vertices in the components of three
objects. -/
theorem exists_compSpace_point {x y z : X.Obj} {K : Fin n → SimplexCategory}
    (c : ((X.curry _⦋2⦌).obj (op K)) _⦋0⦌)
    (h : ∀ i : Fin 3,
      SSet.π₀.mk (((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op).app (op K)).app (op ⦋0⦌) c) =
        SSet.π₀.mk ((X.map (toZero ((consFunctor n).obj (⦋0⦌, K))).op).app (op ⦋0⦌)
          (![x, y, z] i))) :
    ∃ t : ((X.compSpace x y z).obj (op K)) _⦋0⦌,
      (hoPullback.fst ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
        (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))).app (op K))
        ((lift (X.objPoint x) (lift (X.objPoint y) (X.objPoint z))).app (op K))).app
          (op ⦋0⦌) t = c := by
  let Z := (X.curry _⦋0⦌).obj (op K)
  have : SSet.KanComplex Z := hX.2.1 _
  have := kanComplex_tensor Z Z
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌)).obj (op K)) :=
    kanComplex_tensor Z (Z ⊗ Z)
  let pt₀ : (Δ[0] : SSet.{w}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have cst : ∀ z : Z _⦋0⦌, z = (SSet.const z : Δ[0] ⟶ Z).app (op ⦋0⦌) pt₀ := fun z => by simp
  obtain ⟨t, ht, -⟩ := hoPullback.exists_app_fst_eq_of_π₀_mk_eq
    (f := (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
      (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))).app (op K))
    (g := (lift (X.objPoint x) (lift (X.objPoint y) (X.objPoint z))).app (op K)) c pt₀
    (π₀_mk_prod_eq ((h 0).trans (congrArg SSet.π₀.mk (cst _)))
      (π₀_mk_prod_eq ((h 1).trans (congrArg SSet.π₀.mk (cst _)))
        ((h 2).trans (congrArg SSet.π₀.mk (cst _)))))
  exact ⟨t, ht⟩

end Edges

section Whisker

open scoped Bicategory

/-- A 2-morphism which is, up to isomorphisms, the composite along an object of a factor through
`f` and another 2-morphism factors through the composite of `f` with an identity. -/
theorem exists_eq_comp_of_whiskerRight {B : Type*} [Bicategory B] {a b c : B} {x x' m m' : a ⟶ b}
    {y y' n : b ⟶ c} {z z' q q' : a ⟶ c} {φ : x ⟶ x'} {ψ : y ⟶ y'} {χ : z ⟶ z'} {h : q ⟶ q'}
    {k : x ≫ y ≅ z} {k' : x' ≫ y' ≅ z'} (p : x ⟶ m) (f : m ⟶ m') (r : m' ⟶ x')
    (hφ : φ = p ≫ f ≫ r) (j : n ≅ y) (i : m ≫ n ≅ q) (i' : m' ≫ n ≅ q')
    (hi : (f ▷ n ≫ m' ◁ 𝟙 n) ≫ i'.hom = i.hom ≫ h)
    (hk : (φ ▷ y ≫ x' ◁ ψ) ≫ k'.hom = k.hom ≫ χ) :
    ∃ (p' : z ⟶ q) (r' : q' ⟶ z'), χ = p' ≫ h ≫ r' := by
  refine ⟨k.inv ≫ p ▷ y ≫ m ◁ j.inv ≫ i.hom, i'.inv ≫ m' ◁ j.hom ≫ r ▷ y ≫ x' ◁ ψ ≫ k'.hom, ?_⟩
  have hf : f ▷ n = i.hom ≫ h ≫ i'.inv := by
    rw [← Category.assoc, ← hi]
    simp
  have hy : m ◁ j.inv ≫ f ▷ n ≫ m' ◁ j.hom = f ▷ y := by
    rw [Bicategory.whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id,
      Bicategory.whiskerLeft_id, Category.comp_id]
  rw [← Iso.inv_comp_eq, hφ, Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight, ← hy,
    hf] at hk
  simpa only [Category.assoc] using hk.symm

end Whisker

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {C D E : FinTensorCat.{w, w, w + 1} k}

/-- A class of 2-morphisms between 1-morphisms of the labels of `C` and `D` is zero when it
factors through the class of a bimodule functor all of whose values are zero. -/
def IsZeroClass {x y : (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).Obj}
    (φ : hoCat.mk x ⟶ hoCat.mk y) : Prop :=
  ∃ (M N : FinBimodCat k C D) (a : hoCat.mk x ⟶ hoCat.mk (P.one M)) (F : M ⟶ N)
    (b : hoCat.mk (P.one N) ⟶ hoCat.mk y),
      φ = a ≫ twoClass P F ≫ b ∧ ∀ m, IsZero (F.toFunctor.obj m)

variable {P}

namespace IsZeroClass

variable {x y z : (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).Obj}

/-- A functor with zero class is zero. -/
theorem isZero_obj {M N : FinBimodCat k C D} {H : M ⟶ N} (h : IsZeroClass P (twoClass P H))
    (m : M.carrier) : IsZero (H.toFunctor.obj m) := by
  obtain ⟨M', N', a, F, b, e, hF⟩ := h
  obtain ⟨A', rfl⟩ := exists_twoClass_eq P a
  obtain ⟨B', rfl⟩ := exists_twoClass_eq P b
  rw [← twoClass_comp, ← twoClass_comp, twoClass_eq_iff] at e
  obtain ⟨i⟩ := e
  have := B'.isRightExactLinear.1
  exact IsZero.of_iso (Y := B'.toFunctor.obj (F.toFunctor.obj (A'.toFunctor.obj m)))
    (B'.toFunctor.map_isZero (hF _))
    { hom := i.hom.1.app m
      inv := i.inv.1.app m
      hom_inv_id := congrArg (fun t : H ⟶ H => t.1.app m) i.hom_inv_id
      inv_hom_id := congrArg (fun t : A' ≫ F ≫ B' ⟶ A' ≫ F ≫ B' => t.1.app m) i.inv_hom_id }

/-- Composing on the left keeps a zero class zero. -/
theorem comp_left (f : hoCat.mk x ⟶ hoCat.mk y) {φ : hoCat.mk y ⟶ hoCat.mk z}
    (h : IsZeroClass P φ) : IsZeroClass P (f ≫ φ) := by
  obtain ⟨M, N, a, F, b, rfl, hF⟩ := h
  exact ⟨M, N, f ≫ a, F, b, (Category.assoc _ _ _).symm, hF⟩

/-- Composing on the right keeps a zero class zero. -/
theorem comp_right {φ : hoCat.mk x ⟶ hoCat.mk y} (f : hoCat.mk y ⟶ hoCat.mk z)
    (h : IsZeroClass P φ) : IsZeroClass P (φ ≫ f) := by
  obtain ⟨M, N, a, F, b, rfl, hF⟩ := h
  exact ⟨M, N, a, F, b ≫ f, by simp only [Category.assoc], hF⟩

/-- Whether a class is zero depends only on its component of edges. -/
theorem of_arrowClass {x' y' : (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).Obj}
    {φ : hoCat.mk x ⟶ hoCat.mk y} (h : IsZeroClass P φ) (ψ : hoCat.mk x' ⟶ hoCat.mk y')
    (e : arrowClass (isCompleteNFoldSegal_oneHom P C D) φ =
      arrowClass (isCompleteNFoldSegal_oneHom P C D) ψ) : IsZeroClass P ψ := by
  obtain ⟨u, v, rfl⟩ := exists_iso_of_arrowClass_eq (isCompleteNFoldSegal_oneHom P C D) φ ψ e
  exact (h.comp_right v.hom).comp_left u.hom

end IsZeroClass

variable (P)

/-- Every component of edges between 1-morphisms is that of the class of a bimodule functor. -/
theorem exists_twoClass_arrowClass_eq
    (e : ((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).zeroSlice _⦋1⦌) _⦋0⦌) :
    ∃ (M N : FinBimodCat k C D) (F : M ⟶ N),
      arrowClass (isCompleteNFoldSegal_oneHom P C D) (twoClass P F) = SSet.π₀.mk e := by
  let Y := oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)
  obtain ⟨y₀, hy₀⟩ := objZero_surjective Y
    ((Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) e)
  obtain ⟨y₁, hy₁⟩ := objZero_surjective Y
    ((Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) e)
  obtain ⟨φ, hφ⟩ := exists_arrowClass_eq (isCompleteNFoldSegal_oneHom P C D) (x := y₀) (y := y₁) e
    fun i => by
      fin_cases i
      · exact congrArg SSet.π₀.mk hy₀.symm
      · exact congrArg SSet.π₀.mk hy₁.symm
  obtain ⟨M, ⟨i₀⟩⟩ := exists_iso_one P (hoCat.mk y₀)
  obtain ⟨N, ⟨i₁⟩⟩ := exists_iso_one P (hoCat.mk y₁)
  obtain ⟨F, hF⟩ := exists_twoClass_eq P (i₀.hom ≫ φ ≫ i₁.inv)
  exact ⟨M, N, F, by rw [hF, arrowClass_comp_left, arrowClass_comp_right, hφ]⟩

variable {P}

/-- A 2-morphism each of whose lifts has only identities as endomorphisms has zero classes. -/
theorem IsZeroClass.of_trivial {x y : (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).Obj}
    (φ : hoCat.mk x ⟶ hoCat.mk y) (p : (((A.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).Obj)
    (hp : ∀ (a b : (A.obj (1 : ℕ)).Obj) (f g : (oneHom (A.obj (1 : ℕ)) a b).Obj)
      (θ : (twoHom (A.obj (1 : ℕ)) f g).Obj),
      IsEquivalentObj (((A.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌)
        (objMap (TCPresentation.doubleArrowMap _ f g) θ) p →
      ∀ η : ((twoHom (A.obj (1 : ℕ)) f g).homSpace θ θ).Obj,
        IsEquivalentObj ((twoHom (A.obj (1 : ℕ)) f g).homSpace θ θ) η
          ((twoHom (A.obj (1 : ℕ)) f g).idHom θ))
    (e : ((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).zeroSlice _⦋1⦌) _⦋0⦌)
    (hφ : arrowClass (isCompleteNFoldSegal_oneHom P C D) φ = SSet.π₀.mk e)
    (he : SSet.π₀.mk (((TCPresentation.homSpaceArrow _ (P.obj C) (P.obj D)).app _).app (op ⦋0⦌) e) =
      SSet.π₀.mk p) : IsZeroClass P φ := by
  obtain ⟨M, N, F, hF⟩ := exists_twoClass_arrowClass_eq P e
  refine IsZeroClass.of_arrowClass (φ := twoClass P F)
    ⟨M, N, 𝟙 _, F, 𝟙 _, by rw [Category.id_comp, Category.comp_id], ?_⟩ φ (hF.trans hφ.symm)
  have h₂ : IsCompleteNFoldSegal (((A.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌) :=
    have hX := P.complete
    ⟨(hX.1.curry_obj ⦋1⦌).curry_obj ⦋1⦌, fun _ => hX.2.1 _,
      fun i => ((hX.2.2 i.succ.succ).curry_obj ⦋1⦌).curry_obj ⦋1⦌⟩
  have heq : SSet.π₀.mk (objMap (TCPresentation.doubleArrowMap _ (P.one M) (P.one N)) (P.two F)) =
      SSet.π₀.mk p := by
    have h₀ : SSet.π₀.mk (objMap (TCPresentation.homSpaceArrow
        (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)) (P.one M) (P.one N)) (P.two F)) =
        SSet.π₀.mk e :=
      (arrowClass_homMk (isCompleteNFoldSegal_oneHom P C D) (P.two F)).symm.trans hF
    exact (π₀_mk_app_eq (((curryMap (TCPresentation.homSpaceArrow (A.obj (1 : ℕ)) (P.obj C)
      (P.obj D))).app (op ⦋1⦌)).app (op (zeroIndex 1))) h₀).trans he
  refine isZero_obj_of_subsingleton_end F fun η => P.three_injective η (𝟙 F) ?_
  have hη : ∀ η' : F ⟶ F, hoCat.homMk (P.three η') = 𝟙 (hoCat.mk (P.two F)) := fun η' =>
    (hoCat.homMk_eq_of_isEquivalentObj (hp _ _ (P.one M) (P.one N) (P.two F)
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal h₂ _ _).2 heq) (P.three η'))).trans
      (hoCat.homMk_idHom _)
  exact (homMk_eq_iff (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_oneHom P C D)
    (P.one M) (P.one N))).1 ((hη η).trans (hη (𝟙 F)).symm)

/-- **Composites along a 1-morphism.** The long edge of a triangle with a zero first short edge
has a zero class. -/
theorem IsZeroClass.of_triangle
    (t : ((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).zeroSlice _⦋2⦌) _⦋0⦌)
    (h : ∀ {x y : (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).Obj}
      (φ : hoCat.mk x ⟶ hoCat.mk y), arrowClass (isCompleteNFoldSegal_oneHom P C D) φ =
        SSet.π₀.mk (((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).zeroSlice.δ 2).app (op ⦋0⦌) t) →
      IsZeroClass P φ)
    {x y : (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).Obj} (ψ : hoCat.mk x ⟶ hoCat.mk y)
    (hψ : arrowClass (isCompleteNFoldSegal_oneHom P C D) ψ =
      SSet.π₀.mk (((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).zeroSlice.δ 1).app (op ⦋0⦌) t)) :
    IsZeroClass P ψ := by
  obtain ⟨M, N, F, hF⟩ := exists_twoClass_arrowClass_eq P
    (((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).zeroSlice.δ 2).app (op ⦋0⦌) t)
  obtain ⟨M', N', G, hG⟩ := exists_twoClass_arrowClass_eq P
    (((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).zeroSlice.δ 0).app (op ⦋0⦌) t)
  obtain ⟨w, hw⟩ := exists_comp_arrowClass (isCompleteNFoldSegal_oneHom P C D) (twoClass P F)
    (twoClass P G) t hF hG
  exact ((h _ hF).comp_right (w.hom ≫ twoClass P G)).of_arrowClass ψ (hw.trans hψ.symm)

/-- **Composites along an object.** The composite of an arrow of witnesses with a zero first side
is zero. -/
theorem IsZeroClass.horizontal
    {t t' : ((A.obj (1 : ℕ)).compSpace (P.obj C) (P.obj D) (P.obj E)).Obj}
    (u : hoCat.mk t ⟶ hoCat.mk t')
    (h : IsZeroClass P ((hoCat.map ((A.obj (1 : ℕ)).compFirst (P.obj C) (P.obj D) (P.obj E))).map
      u)) :
    IsZeroClass P ((hoCat.map ((A.obj (1 : ℕ)).compComposite (P.obj C) (P.obj D) (P.obj E))).map
      u) := by
  obtain ⟨M, M', a, F, b, hu, hF⟩ := h
  obtain ⟨N, ⟨j⟩⟩ := exists_iso_one P
    (hoCat.mk (objMap ((A.obj (1 : ℕ)).compSecond (P.obj C) (P.obj D) (P.obj E)) t))
  obtain ⟨Q, ⟨c⟩⟩ := FinBimodCat.exists_composite M N
  obtain ⟨Q', ⟨c'⟩⟩ := FinBimodCat.exists_composite M' N
  obtain ⟨H, hH⟩ : ∃ H : Q ⟶ Q', c.IsInduced c' F (𝟙 N) H :=
    c.isRelativeDeligneProduct.exists_isInducedFunctor Q'.isFiniteAbelian.abelian
      c.isBimoduleBalanced c'.isBimoduleBalanced (fun a => Q.leftAction_bilinear.1 a)
      (fun γ => Q.rightAction_bilinear.1 γ) (fun a => Q'.leftAction_bilinear.1 a)
      (fun γ => Q'.rightAction_bilinear.1 γ) F (𝟙 N)
  have hn := (reading P).comp_natural hH
  rw [(reading P).two_id] at hn
  obtain ⟨p, r, e⟩ := exists_eq_comp_of_whiskerRight
    ((arrFunctor P.complete _ _).map a) ((reading P).two F) ((arrFunctor P.complete _ _).map b)
    (((arrFunctor P.complete (P.obj C) (P.obj D)).congr_map hu).trans
      (((arrFunctor P.complete _ _).map_comp _ _).trans
        (congrArg (_ ≫ ·) ((arrFunctor P.complete _ _).map_comp _ _))))
    ((arrFunctor P.complete (P.obj D) (P.obj E)).mapIso j) ((reading P).comp c)
    ((reading P).comp c') hn
    ((congrArg (· ≫ _) (horHom_eq P.complete _ _).symm).trans (compIso_natural P.complete u))
  obtain ⟨p, rfl⟩ := (arrFunctor P.complete _ _).map_surjective p
  obtain ⟨r, rfl⟩ := (arrFunctor P.complete _ _).map_surjective r
  exact ⟨Q, Q', p, H, r, (arrFunctor P.complete _ _).map_injective (e.trans
    (((arrFunctor P.complete _ _).map_comp _ _).trans
      (congrArg (_ ≫ ·) ((arrFunctor P.complete _ _).map_comp _ _))).symm),
    fun q => isZero_induced_of_left hH hF q⟩

end HigherFusion

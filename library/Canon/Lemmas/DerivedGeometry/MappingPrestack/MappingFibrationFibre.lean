import Canon.Lemmas.DerivedGeometry.MappingPrestack.Currying
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationLeft
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UncurryEquivalence
import Canon.Lemmas.InfinityCat.LocalFibrewiseInvertible
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsMap
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PushoutArrows
import Canon.Lemmas.InfinityCat.ReflectiveRestriction

/-!
# Fibres of a map to a mapping object, read on pairs

A map `e` to the mapping object of `N` and `W` sends a map `h` from a left fibration `D` to a map
out of the triples of `D`, and on constant triples this is `h` on the first component followed by
the evaluation of `e`.  So `e` is a weak equivalence on the fibre at `a` as soon as composition
with its evaluation is one on maps out of the arrows from `a`.

## Main results

* `InfinityCat.mappingFibration.postcomp_curriedMap_precomp_constTriple`
* `InfinityCat.mappingFibration.isWeakEquivalence_fibre_of_pairsComp`
* `InfinityCat.mappingFibration.isWeakEquivalence_pairsComp_of_transport`: composition with a
  transported family is a weak equivalence when transport of the maps on its values is.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} {N W T : Over S}

/-- The value of evaluation at a simplex of maps is that simplex. -/
theorem whiskerLeft_yonedaEquiv_symm_ev {A B C : SSet.{u}} {p : A ⟶ C} {q : B ⟶ C}
    {n : SimplexCategoryᵒᵖ} (h : (mapOver p q).obj n) :
    (A ◁ SSet.yonedaEquiv.symm h) ≫ mapOver.ev p q = h.1 := by
  have hid : mapOver.curry p q (mapOver.ev p q) (mapOver.ev_comp p q) = 𝟙 _ :=
    mapOver.hom_ext _ _ (by rw [mapOver.whiskerLeft_curry_ev, MonoidalCategory.whiskerLeft_id,
      Category.id_comp])
  have := congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app hid n) h)
  dsimp [mapOver.curry] at this
  exact this

/-- The point of a pair of a cylinder. -/
theorem cylinderPair_fst' {T' B Z : SSet.{u}} (q : T' ⟶ B) (z : Z ⟶ B) (A : SSet.{u}) :
    cylinderPair q z A ≫ pullback.fst (fst T' A ≫ q) z = pullback.fst q z ▷ A := by
  rw [cylinderPair, pullback.lift_fst]
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- A map to `T` and a point of `N` over the same point of the base, as a pair. -/
def pairsEval (D : Over S) (N T : Over S) :
    pullback D.hom N.hom ⊗ mapOver D.hom T.hom ⟶ pullback T.hom N.hom :=
  pullback.lift ((pullback.fst D.hom N.hom ▷ _) ≫ mapOver.ev D.hom T.hom)
    (fst _ _ ≫ pullback.snd D.hom N.hom) (by
      rw [Category.assoc, mapOver.ev_comp, whiskerRight_fst_assoc, pullback.condition,
        Category.assoc])

/-- The first part of an evaluated pair. -/
theorem pairsEval_fst (D : Over S) (N T : Over S) :
    pairsEval D N T ≫ pullback.fst T.hom N.hom =
      (pullback.fst D.hom N.hom ▷ _) ≫ mapOver.ev D.hom T.hom :=
  pullback.lift_fst _ _ _

/-- The second part of an evaluated pair. -/
theorem pairsEval_snd (D : Over S) (N T : Over S) :
    pairsEval D N T ≫ pullback.snd T.hom N.hom = fst _ _ ≫ pullback.snd D.hom N.hom :=
  pullback.lift_snd _ _ _

/-- Maps from `D` to `T`, followed by a map out of the pairs of `T`. -/
def pairsComp (D : Over S) (φ : Over.mk (pullback.snd T.hom N.hom ≫ N.hom) ⟶ W) :
    mapOver D.hom T.hom ⟶ mapOver (pullback.snd D.hom N.hom ≫ N.hom) W.hom :=
  mapOver.curry _ _ (pairsEval D N T ≫ φ.left) (by
    refine (Category.assoc _ _ _).trans ((congrArg (pairsEval D N T ≫ ·) (Over.w φ)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ N.hom) (pairsEval_snd D N T)).trans
      (Category.assoc _ _ _)))

/-- Composing with a map to the mapping object, read on pairs, is composing with its evaluation. -/
theorem postcomp_curriedMap_precomp_constTriple (D : Over S) (e : T ⟶ mappingFibration N W) :
    mapOver.postcomp D.hom e.left (Over.w e) ≫ curriedMap D N W ≫
        mapOver.precomp (constTriple D.hom N.hom) (constTriple_hom D.hom N.hom) W.hom =
      pairsComp D (uncurry e) := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext ?_
  let A := SSet.stdSimplex.obj n.unop
  let f : cylinderOver D A ⟶ mappingFibration N W :=
    (Over.homMk h.1 h.2 : cylinderOver D A ⟶ T) ≫ e
  change (constTriple D.hom N.hom ▷ A) ≫ cylinderTriple D.hom N.hom A ≫ adjunctMap f =
    (pullback D.hom N.hom ◁ SSet.yonedaEquiv.symm h) ≫ pairsEval D N T ≫ (uncurry e).left
  rw [← Category.assoc, constTriple_cylinderTriple, Category.assoc]
  refine (congrArg (cylinderPair D.hom N.hom A ≫ ·) (constTriple_adjunctMap f)).trans ?_
  simp only [uncurry, Over.comp_left, Over.homMk_left]
  simp only [← Category.assoc]
  refine congrArg (· ≫ (eval N W).left) (pullback.hom_ext ?_ ?_)
  · simp only [Category.assoc, pullback.lift_fst, f, Over.comp_left, Over.homMk_left]
    rw [reassoc_of% pairsEval_fst D N T, whisker_exchange_assoc]
    rw [reassoc_of% whiskerLeft_yonedaEquiv_symm_ev (p := D.hom) (q := T.hom) h]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (h.1 ≫ e.left)) (cylinderPair_fst' D.hom N.hom A))
  · simp only [Category.assoc, pullback.lift_snd, pairsEval_snd, whiskerLeft_fst_assoc]
    exact pullback.lift_snd _ _ _

/-- **A map to the mapping object is an equivalence on the fibre at `a`** if composition with
its evaluation is one on maps out of the arrows from `a`. -/
theorem isWeakEquivalence_fibre_of_pairsComp [SSet.Quasicategory S]
    (hT : SSet.leftFibrations T.hom) (hW : SSet.leftFibrations W.hom)
    (e : T ⟶ mappingFibration N W) (a : S _⦋0⦌)
    (h : HigherCat.IsWeakEquivalence
      (pairsComp (outArrows (SSet.const a : Δ[0] ⟶ S)) (uncurry e))) :
    HigherCat.IsWeakEquivalence
      (pullback.map T.hom (SSet.const (X := Δ[0]) a)
        (mappingFibration N W).hom (SSet.const a) e.left (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (Over.w e).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  refine (mapOver.isWeakEquivalence_postcomp_const_iff a e.left (Over.w e)).1 ?_
  have hM : SSet.leftFibrations (mappingFibration N W).hom := leftFibrations_hom hW
  let q : Δ[0] ⟶ S := SSet.const a
  have := mono_constPair q
  have hi := hT.isWeakEquivalence_precomp _ (leftAnodyne_constPair q) (constPair_hom q)
  have hi' := hM.isWeakEquivalence_precomp _ (leftAnodyne_constPair q) (constPair_hom q)
  refine hi.of_comp_left ?_
  rw [← mapOver.postcomp_precomp]
  refine HigherCat.IsWeakEquivalence.comp ?_ hi'
  refine HigherCat.IsWeakEquivalence.of_comp_right
    ((HigherCat.isWeakEquivalence_of_isIso (curriedMap (outArrows q) N W)).comp
      (isWeakEquivalence_precomp_constTriple _ (MarkedPair.leftFibrations_outArrows a) N.hom W.hom))
    ?_
  rw [postcomp_curriedMap_precomp_constTriple]
  exact h

/-- Restriction of maps along an isomorphism is an isomorphism. -/
theorem isIso_precomp {A A' B E : SSet.{u}} {p : A' ⟶ B} {p' : A ⟶ B} (f : A' ⟶ A) [IsIso f]
    (hf : f ≫ p' = p) (q : E ⟶ B) : IsIso (mapOver.precomp f hf q) :=
  ⟨mapOver.precomp (inv f) ((IsIso.inv_comp_eq f).2 hf.symm) q,
    by rw [SSet.ArrowRetraction.precomp_comp]; exact precomp_id q _ _ (IsIso.inv_hom_id f),
    by rw [SSet.ArrowRetraction.precomp_comp]; exact precomp_id q _ _ (IsIso.hom_inv_id f)⟩

/-- **Composition with transported families.** Let `T` and `U` be pulled back from `fg` along `a`
and `b`, and let the evaluation `φ` be the end of a homotopy `L` over `ω`.  If, after
re-indexing along isomorphisms, transport along `ω` is a weak equivalence of maps into `fg`,
composition with `φ` is one of maps out of `D`. -/
theorem isWeakEquivalence_pairsComp_of_transport {E B P K O' : SSet.{u}} {fg : E ⟶ B}
    {a b : S ⟶ B} (D : Over S) (ρ : N.left ⟶ P) (ω : P ⊗ Δ[1] ⟶ B)
    (L : pullback (pullback.snd fg a) N.hom ⊗ Δ[1] ⟶ E)
    (hL₀ : SSet.ι₀ ≫ L = pullback.fst _ _ ≫ pullback.fst fg a)
    (hL : L ≫ fg = ((pullback.snd _ _ ≫ ρ) ▷ Δ[1]) ≫ ω)
    (φ : Over.mk (pullback.snd (pullback.snd fg a) N.hom ≫ N.hom) ⟶ Over.mk (pullback.snd fg b))
    (hφ : φ.left ≫ pullback.fst fg b = SSet.ι₁ ≫ L)
    (g : O' ⟶ D.left) [IsIso g] (β : K ⟶ pullback D.hom N.hom) [IsIso β] (r : K ⟶ O')
    (hβ : β ≫ pullback.fst D.hom N.hom = r ≫ g) (p : K ⟶ P)
    (hp : β ≫ pullback.snd D.hom N.hom ≫ ρ = p)
    {a' : O' ⟶ B} (ha : g ≫ D.hom ≫ a = a') {b' : K ⟶ B}
    (hb : β ≫ (pullback.snd D.hom N.hom ≫ N.hom) ≫ b = b')
    (hfin : ∀ (Ψ : mapOver a' fg ⟶ mapOver b' fg) (H : (K ⊗ mapOver a' fg) ⊗ Δ[1] ⟶ E),
      SSet.ι₀ ≫ H = r ▷ _ ≫ mapOver.ev a' fg →
      H ≫ fg = fst K _ ▷ Δ[1] ≫ p ▷ Δ[1] ≫ ω →
      SSet.ι₁ ≫ H = K ◁ Ψ ≫ mapOver.ev b' fg → HigherCat.IsWeakEquivalence Ψ) :
    HigherCat.IsWeakEquivalence (pairsComp (T := Over.mk (pullback.snd fg a)) D φ) := by
  let F := (mapOverIsoOfIsPullback (IsPullback.of_hasPullback fg a) D.hom).hom ≫
    mapOver.precomp g ha fg
  let G := (mapOverIsoOfIsPullback (IsPullback.of_hasPullback fg b)
    (pullback.snd D.hom N.hom ≫ N.hom)).hom ≫ mapOver.precomp β hb fg
  have hF : O' ◁ F ≫ mapOver.ev a' fg =
      g ▷ _ ≫ mapOver.ev D.hom (pullback.snd fg a) ≫ pullback.fst fg a := by
    simp only [F, mapOverIsoOfIsPullback, MonoidalCategory.whiskerLeft_comp_assoc,
      mapOver.whiskerLeft_precomp_ev]
    rw [whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev]
  have hG : K ◁ G ≫ mapOver.ev b' fg = β ▷ _ ≫
      mapOver.ev (pullback.snd D.hom N.hom ≫ N.hom) (pullback.snd fg b) ≫ pullback.fst fg b := by
    simp only [G, mapOverIsoOfIsPullback, MonoidalCategory.whiskerLeft_comp_assoc,
      mapOver.whiskerLeft_precomp_ev]
    rw [whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev]
  have := isIso_precomp g ha fg
  have := isIso_precomp β hb fg
  have : IsIso F := inferInstance
  have : IsIso G := inferInstance
  let Ψ := inv F ≫ pairsComp (T := Over.mk (pullback.snd fg a)) D φ ≫ G
  let J := β ▷ _ ≫ _ ◁ inv F ≫ pairsEval D N (Over.mk (pullback.snd fg a))
  have hev : mapOver.ev a' fg =
      g ▷ _ ≫ D.left ◁ inv F ≫ mapOver.ev D.hom (pullback.snd fg a) ≫ pullback.fst fg a := by
    rw [← whisker_exchange_assoc, ← hF]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  suffices h : HigherCat.IsWeakEquivalence Ψ from
    (HigherCat.isWeakEquivalence_of_isIso G).of_comp_right
      ((HigherCat.isWeakEquivalence_of_isIso (inv F)).of_comp_left h)
  let T : Over S := Over.mk (pullback.snd fg a)
  have e₁ : pairsEval D N T ≫ pullback.fst (pullback.snd fg a) N.hom =
      pullback.fst D.hom N.hom ▷ _ ≫ mapOver.ev D.hom (pullback.snd fg a) := pairsEval_fst D N T
  have e₂ : pairsEval D N T ≫ pullback.snd (pullback.snd fg a) N.hom =
      fst _ (mapOver D.hom (pullback.snd fg a)) ≫ pullback.snd D.hom N.hom := pairsEval_snd D N T
  refine hfin Ψ (J ▷ Δ[1] ≫ L) ?_ ?_ ?_
  · rw [SSet.ι₀_comp_assoc, hL₀]
    refine Eq.trans ?_ (congrArg (r ▷ _ ≫ ·) hev).symm
    simp only [J, Category.assoc]
    rw [reassoc_of% e₁, whisker_exchange_assoc, ← comp_whiskerRight_assoc, hβ,
      comp_whiskerRight_assoc]
  · rw [Category.assoc, hL, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
    refine congrArg (fun f => f ▷ Δ[1] ≫ ω) ?_
    simp only [J, Category.assoc]
    rw [reassoc_of% e₂, whiskerLeft_fst_assoc, whiskerRight_fst_assoc, hp]
  · rw [SSet.ι₁_comp_assoc, ← hφ]
    simp only [Ψ, MonoidalCategory.whiskerLeft_comp_assoc, hG]
    refine Eq.trans ?_
      (congrArg (K ◁ inv F ≫ ·) (whisker_exchange_assoc β (pairsComp (T := T) D φ) _)).symm
    refine Eq.trans ?_ (whisker_exchange_assoc β (inv F) _).symm
    have hc : pullback D.hom N.hom ◁ pairsComp (T := T) D φ ≫
        mapOver.ev (pullback.snd D.hom N.hom ≫ N.hom) (pullback.snd fg b) =
        pairsEval D N T ≫ φ.left := mapOver.whiskerLeft_curry_ev _ _ _ _
    simp only [J, Category.assoc]
    refine congrArg (fun f => β ▷ _ ≫ _ ◁ inv F ≫ f) ?_
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst fg b) hc.symm)).trans
      (Category.assoc _ _ _)

end InfinityCat.mappingFibration

end

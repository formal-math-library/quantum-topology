import Canon.Lemmas.ChainFactorization.EnvelopeEdges
import Canon.Lemmas.Checks.FactorizationHomology.CubeEnvelope.Square
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare

/-!
# The nerve of the active arrows of pointed finite sets

The ∞-category of active arrows in the nerve of pointed finite sets is the nerve of the category of
active arrows.  So the symmetric monoidal envelope of an ∞-operad is its fibre product with this
nerve, over the sources of the arrows.

## Main results

* `ChainFactorization.exists_isPullback_symmetricMonoidalEnvelope`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory InfinityCat SSet
open SSet.AssocSemiInert (curry_comp_evalArrow edgeOfArrowVertex_curry)
open Checks.CubeEnvelope (map_comp_evalArrow edgeOfArrowVertex_map hom_ext_arrows exists_natTrans
  arrow_hom_heq)

noncomputable section

namespace ChainFactorization

namespace ActiveArrow

/-- The active arrows, as arrows of the nerve of pointed finite sets. -/
def toArrows : nerve ActiveArrow.{u} ⟶ (ihom Δ[1]).obj NFin.{u} :=
  curry ((β_ Δ[1] (nerve ActiveArrow.{u})).hom ≫ nerveHomotopy (D := FinPtd.{u}) arrow)

/-- The sources of the arrows. -/
theorem toArrows_comp_evalArrow_zero : toArrows.{u} ≫ evalArrow _ 0 = sourceMap := by
  rw [toArrows, curry_comp_evalArrow]
  exact ι₀_nerveHomotopy (D := FinPtd.{u}) arrow

/-- The targets of the arrows. -/
theorem toArrows_comp_evalArrow_one : toArrows.{u} ≫ evalArrow _ 1 = targetMap := by
  rw [toArrows, curry_comp_evalArrow]
  exact ι₁_nerveHomotopy (D := FinPtd.{u}) arrow

/-- The arrow at a vertex. -/
theorem edgeOfArrowVertex_toArrows (f : ActiveArrow.{u}) :
    edgeOfArrowVertex (toArrows.app _ (nerveEquiv.symm f)) = ComposableArrows.mk₁ (arrow.app f) :=
  (edgeOfArrowVertex_curry _ _).trans (component_nerveHomotopy arrow f)

/-- The arrows at the vertices of a string of active arrows. -/
theorem edgeOfArrowVertex_map_toArrows {d : SimplexCategoryᵒᵖ} (T : (nerve ActiveArrow.{u}).obj d)
    (θ : ⦋0⦌ ⟶ d.unop) : edgeOfArrowVertex
      (((ihom Δ[1]).obj NFin.{u}).map θ.op (toArrows.app d T)) =
        ComposableArrows.mk₁ (arrow.app (T.obj (θ.toOrderHom 0))) := by
  have h : (nerve ActiveArrow.{u}).map θ.op T = nerveEquiv.symm (T.obj (θ.toOrderHom 0)) :=
    ComposableArrows.ext₀ rfl
  rw [← NatTrans.naturality_apply, h]
  exact edgeOfArrowVertex_toArrows _

/-- A string of active arrows is determined by the arrows of the nerve. -/
theorem toArrows_app_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective (toArrows.{u}.app d) := by
  intro S T h
  have hl : sourceMap.app d S = sourceMap.app d T := by
    rw [← toArrows_comp_evalArrow_zero]
    exact congrArg ((evalArrow NFin.{u} 0).app d) h
  have hr : targetMap.app d S = targetMap.app d T := by
    rw [← toArrows_comp_evalArrow_one]
    exact congrArg ((evalArrow NFin.{u} 1).app d) h
  have ho : ∀ i, S.obj i = T.obj i := fun i => by
    have hi := congrArg (fun s => edgeOfArrowVertex (((ihom Δ[1]).obj NFin.{u}).map
      (SimplexCategory.const ⦋0⦌ d.unop i).op s)) h
    simp only [edgeOfArrowVertex_map_toArrows] at hi
    exact ObjectProperty.FullSubcategory.ext (congrArg ComposableArrows.arrowEquiv hi)
  have key : ∀ {A B A' B' : ActiveArrow.{u}} (_ : A = A') (_ : B = B') (g : A ⟶ B) (g' : A' ⟶ B'),
      source.map g ≍ source.map g' → target.map g ≍ target.map g' → g ≍ g' := by
    rintro A B _ _ rfl rfl g g' h h'
    exact heq_of_eq (hom_ext (eq_of_heq h) (eq_of_heq h'))
  exact CategoryTheory.Functor.hext ho fun i j f => key (ho i) (ho j) _ _
    (CategoryTheory.Functor.hcongr_hom hl f) (CategoryTheory.Functor.hcongr_hom hr f)

/-- The active arrows, in the other nerve. -/
def toPointedArrows : nerve ActiveArrow.{u} ⟶ (ihom Δ[1]).obj finPointedNerve.{u} :=
  toArrows ≫ (ihom Δ[1]).map nfinIso.hom

/-- They are active. -/
theorem range_toPointedArrows_le :
    Subcomplex.range toPointedArrows.{u} ≤ activeArrowCategory (𝟙 finPointedNerve.{u}) := by
  refine le_sSup ?_
  rintro _ ⟨T, rfl⟩
  obtain ⟨f, rfl⟩ := nerveEquiv.symm.surjective T
  have h : edgeOfArrowVertex (toPointedArrows.app _ (nerveEquiv.symm f)) =
      nfinIso.hom.app (op ⦋1⦌) (ComposableArrows.mk₁ (arrow.app f)) :=
    (edgeOfArrowVertex_map _ _).trans (congrArg _ (edgeOfArrowVertex_toArrows f))
  change FinPointed.IsActive
    (edgeOfArrowVertex (toPointedArrows.app _ (nerveEquiv.symm f))).down.hom
  rw [h]
  rintro (_ | c) hc
  · rfl
  · exact absurd hc (f.property c)

/-- The active arrows as a map to the ∞-category of active arrows. -/
def toActive : nerve ActiveArrow.{u} ⟶
    (activeArrowCategory (𝟙 finPointedNerve.{u}) : SSet.{u}) :=
  Subcomplex.lift toPointedArrows range_toPointedArrows_le

/-- **The active arrows of the nerve** of pointed finite sets are the nerve of the active arrows. -/
theorem isIso_toActive : IsIso toActive.{u} := by
  have hb : ∀ d, Function.Bijective (((ihom Δ[1]).map nfinIso.{u}.hom).app d) := fun d =>
    (isIso_iff_bijective _).1 inferInstance
  refine (NatTrans.isIso_iff_isIso_app _).2 fun ⟨⟨m⟩⟩ => (isIso_iff_bijective _).2
    ⟨fun S T h => toArrows_app_injective _ ((hb _).1 (congrArg Subtype.val h)), fun x => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, ((ihom Δ[1]).map nfinIso.{u}.hom).app (op ⦋m⦌) a = x.1 := (hb _).2 x.1
  let F i : ComposableArrows FinPtd.{u} m := (evalArrow NFin.{u} i).app (op ⦋m⦌) a
  have hF : ∀ i, SSet.yonedaEquiv.symm a ≫ evalArrow NFin.{u} i = SSet.yonedaEquiv.symm (F i) :=
    fun i => SSet.yonedaEquiv_symm_comp _ _
  obtain ⟨α, hα⟩ := exists_natTrans (D := FinPtd.{u}) (SSet.yonedaEquiv.symm a) (hF 0) (hF 1)
  have hact : ∀ i c, α.app i c ≠ none := fun i c hc => by
    have hx := ArrowVertex.mem_largestWith_zero.1 ((activeArrowCategory (𝟙 finPointedNerve.{u})).map
      (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op x.2)
    rw [← ha, ← NatTrans.naturality_apply, edgeOfArrowVertex_map] at hx
    have hi : edgeOfArrowVertex (((ihom Δ[1]).obj NFin.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op a) = ComposableArrows.mk₁ (α.app i) := hα i
    rw [hi] at hx
    exact Option.some_ne_none c (hx (some c) hc)
  let T : ComposableArrows ActiveArrow.{u} m :=
    { obj := fun i => ⟨Arrow.mk (α.app i), hact i⟩
      map := fun f => homMk ((F 0).map f) ((F 1).map f) (α.naturality f)
      map_id := fun i => hom_ext ((F 0).map_id i) ((F 1).map_id i)
      map_comp := fun f g => hom_ext ((F 0).map_comp f g) ((F 1).map_comp f g) }
  refine ⟨T, Subtype.ext (Eq.trans (congrArg
    (((ihom Δ[1]).map nfinIso.{u}.hom).app (op ⦋m⦌)) ?_) ha)⟩
  have : NFin.{u}.IsStrictSegal := inferInstanceAs (nerve FinPtd.{u}).IsStrictSegal
  refine SSet.yonedaEquiv.symm.injective (hom_ext_arrows (Eq.trans ?_ (hF 0).symm)
    (Eq.trans ?_ (hF 1).symm) fun v => ?_)
  · refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)
    exact congrArg (fun f => f.app (op ⦋m⦌) T) toArrows_comp_evalArrow_zero
  · refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)
    exact congrArg (fun f => f.app (op ⦋m⦌) T) toArrows_comp_evalArrow_one
  · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.{u}.symm.surjective v
    exact (edgeOfArrowVertex_map_toArrows (d := op ⦋m⦌) T
      (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)).trans (hα i).symm

/-- The identities are the constant arrows. -/
theorem identityMap_comp_toArrows : identityMap.{u} ≫ toArrows = constArrow _ := by
  have h : identityMap.{u} ▷ Δ[1] ≫ nerveHomotopy (D := FinPtd.{u}) arrow = fst NFin.{u} Δ[1] :=
    (nerveMap_whiskerRight_nerveHomotopy identity.{u} arrow).trans
      ((nerveHomotopy_id (𝟭 FinPtd.{u})).trans (Category.comp_id _))
  rw [toArrows, ← curry_natural_left, constArrow]
  refine congrArg curry ((BraidedCategory.braiding_naturality_right_assoc _ _ _).trans ?_)
  exact congrArg ((β_ Δ[1] NFin.{u}).hom ≫ ·) h

end ActiveArrow

open ActiveArrow

/-- **The symmetric monoidal envelope** of an ∞-operad is its fibre product with the nerve of the
active arrows of pointed finite sets. -/
theorem exists_isPullback_symmetricMonoidalEnvelope {O : SSet.{u}} (p : O ⟶ NFin.{u}) :
    ∃ t : symmetricMonoidalEnvelope (p ≫ nfinIso.hom) ⟶ nerve ActiveArrow.{u},
      IsPullback (pullback.fst _ _) t p sourceMap ∧
        t ≫ targetMap = symmetricMonoidalEnvelope.proj _ ≫ nfinIso.inv ∧
        symmetricMonoidalEnvelope.incl _ ≫ t = p ≫ identityMap := by
  have := isIso_toActive.{u}
  let A := activeArrowCategory (𝟙 finPointedNerve.{u})
  have h₀ : toActive ≫ A.ι ≫ evalArrow _ 0 = sourceMap ≫ nfinIso.hom := by
    rw [toActive, Subcomplex.lift_ι_assoc, toPointedArrows, Category.assoc, map_comp_evalArrow,
      ← Category.assoc, toArrows_comp_evalArrow_zero]
  have h₁ : toActive ≫ A.ι ≫ evalArrow _ 1 = targetMap ≫ nfinIso.hom := by
    rw [toActive, Subcomplex.lift_ι_assoc, toPointedArrows, Category.assoc, map_comp_evalArrow,
      ← Category.assoc, toArrows_comp_evalArrow_one]
  refine ⟨pullback.snd _ _ ≫ inv toActive, ?_, ?_, ?_⟩
  · refine IsPullback.of_iso (IsPullback.of_hasPullback (p ≫ nfinIso.hom) (A.ι ≫ evalArrow _ 0))
      (Iso.refl _) (Iso.refl _) (asIso toActive).symm nfinIso.symm ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
    · simp
    · rw [Iso.symm_hom, Iso.symm_hom, asIso_inv, Iso.comp_inv_eq, Category.assoc, ← h₀,
        IsIso.inv_hom_id_assoc]
  · have h : (pullback.snd (p ≫ nfinIso.hom) (A.ι ≫ evalArrow _ 0) ≫ inv toActive) ≫ targetMap =
        (pullback.snd (p ≫ nfinIso.hom) (A.ι ≫ evalArrow _ 0) ≫ A.ι ≫ evalArrow _ 1) ≫
          nfinIso.inv := by
      rw [Iso.eq_comp_inv, Category.assoc, Category.assoc, ← h₁, IsIso.inv_hom_id_assoc]
    exact h
  · have hi : symmetricMonoidalEnvelope.incl (p ≫ nfinIso.hom) ≫
        pullback.snd (p ≫ nfinIso.hom) (A.ι ≫ evalArrow _ 0) ≫ A.ι =
          (p ≫ nfinIso.hom) ≫ constArrow _ :=
      (pullback.lift_snd_assoc _ _ _ _).trans (Subcomplex.lift_ι _ _)
    have hc : identityMap.{u} ≫ toActive ≫ A.ι = nfinIso.hom ≫ constArrow _ := by
      rw [toActive, Subcomplex.lift_ι, toPointedArrows, ← Category.assoc, identityMap_comp_toArrows,
        constArrow, constArrow, ← curry_natural_right, ← curry_natural_left, whiskerLeft_snd]
    have h : (symmetricMonoidalEnvelope.incl (p ≫ nfinIso.hom) ≫
        pullback.snd (p ≫ nfinIso.hom) (A.ι ≫ evalArrow _ 0)) ≫ inv toActive = p ≫ identityMap := by
      rw [IsIso.comp_inv_eq, ← cancel_mono A.ι]
      refine (Category.assoc _ _ _).trans (hi.trans ?_)
      rw [Category.assoc, Category.assoc, Category.assoc, hc]
    exact (Category.assoc _ _ _).symm.trans h

end ChainFactorization

end

import Canon.ChainFactorization.ModuleEnvelope
import Canon.Lemmas.Checks.FactorizationHomology.CubeEnvelope.Square

/-!
# The envelope of the left module operad as a fibre product

Lurie constructs the symmetric monoidal envelope of an ∞-operad `O^⊗` as the fibre product of `O^⊗`
with the ∞-category of active arrows of pointed finite sets, over the sources of the arrows (*Higher
algebra*, Construction 2.2.4.1).  For the left module operad this fibre product is the nerve of the
category of families of objects of `LM`.

## Main result

* `ChainFactorization.exists_iso_moduleEnvelope`: the isomorphism, over pointed finite sets.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory MonoidalClosed InfinityCat SSet
open SSet.AssocSemiInert (curry_comp_evalArrow edgeOfArrowVertex_curry)
open Checks.CubeEnvelope (map_comp_evalArrow edgeOfArrowVertex_map hom_ext_arrows exists_natTrans)

noncomputable section

namespace ChainFactorization

/-- The left module operad over pointed finite sets, in any universe. -/
def lmPointed : SSet.uliftFunctor.{u}.obj (nerve leftModuleOperad.Pair) ⟶ finPointedNerve.{u} :=
  SSet.uliftFunctor.map (leftModuleOperad ≫ nerveMap FinPtd.toFinPointed)

namespace ModuleFamily

/-- The points of a family, as an object of the left module operad. -/
def pointsFunctor : ModuleFamily.{u} ⥤ leftModuleOperad.Pair where
  obj X := X.points
  map f := f.1.1

/-- The pointed sets of the objects of the left module operad, in any universe. -/
def operadSize : leftModuleOperad.Pair ⥤ FinPtd.{u} where
  obj x := FinPtd.of x.1
  map f := leftModuleOperad.Pair.Hom.map f

/-- The active map from the points to the members of a family. -/
def indexArrow : pointsFunctor.{u} ⋙ operadSize ⟶ indexFunctor where
  app X := fun i => some (X.index i)
  naturality _ _ f := funext fun i => (Option.map_eq_bind.symm).trans (f.2 i).symm

/-- The objects of the left module operad under families, on nerves. -/
def toOperad :
    nerve ModuleFamily.{u} ⟶ SSet.uliftFunctor.{u}.obj (nerve leftModuleOperad.Pair) where
  app _ := ↾fun s => ULift.up (s ⋙ pointsFunctor)
  naturality _ _ _ := rfl

/-- The arrows of the families. -/
def toArrows : nerve ModuleFamily.{u} ⟶ (ihom Δ[1]).obj NFin.{u} :=
  curry ((β_ Δ[1] (nerve ModuleFamily.{u})).hom ≫ nerveHomotopy (D := FinPtd.{u}) indexArrow)

/-- The sources of the arrows are the sets of points. -/
theorem toArrows_comp_evalArrow_zero :
    toArrows.{u} ≫ evalArrow _ 0 = nerveMap (pointsFunctor ⋙ operadSize) := by
  rw [toArrows, curry_comp_evalArrow]
  exact ι₀_nerveHomotopy (D := FinPtd.{u}) indexArrow

/-- The targets of the arrows are the sets of members. -/
theorem toArrows_comp_evalArrow_one : toArrows.{u} ≫ evalArrow _ 1 = nerveMap indexFunctor := by
  rw [toArrows, curry_comp_evalArrow]
  exact ι₁_nerveHomotopy (D := FinPtd.{u}) indexArrow

/-- The arrow of a vertex is that of its family. -/
theorem edgeOfArrowVertex_toArrows (X : ModuleFamily.{u}) :
    edgeOfArrowVertex (toArrows.app _ (nerveEquiv.symm X)) =
      ComposableArrows.mk₁ (indexArrow.app X) :=
  (edgeOfArrowVertex_curry _ _).trans (component_nerveHomotopy indexArrow X)

/-- The arrows at the vertices of a string of families are those of the families. -/
theorem edgeOfArrowVertex_map_toArrows {d : SimplexCategoryᵒᵖ} (T : (nerve ModuleFamily.{u}).obj d)
    (θ : ⦋0⦌ ⟶ d.unop) : edgeOfArrowVertex
      (((ihom Δ[1]).obj NFin.{u}).map θ.op (toArrows.app d T)) =
        ComposableArrows.mk₁ (indexArrow.app (T.obj (θ.toOrderHom 0))) := by
  have h : (nerve ModuleFamily.{u}).map θ.op T = nerveEquiv.symm (T.obj (θ.toOrderHom 0)) :=
    ComposableArrows.ext₀ rfl
  rw [← NatTrans.naturality_apply, h]
  exact edgeOfArrowVertex_toArrows _

/-- A family is determined by its points and its arrow. -/
theorem eq_of_indexArrow {X Y : ModuleFamily.{u}} (h : X.points = Y.points)
    (h' : ComposableArrows.mk₁ (indexArrow.app X) = ComposableArrows.mk₁ (indexArrow.app Y)) :
    X = Y := by
  obtain ⟨n, P, i⟩ := X
  obtain ⟨m, Q, j⟩ := Y
  obtain rfl : P = Q := h
  obtain rfl : n = m := congrArg (fun F : ComposableArrows FinPtd.{u} 1 => (F.obj 1).card) h'
  have h'' : Arrow.mk (indexArrow.app (ModuleFamily.mk n P i)) =
      Arrow.mk (indexArrow.app (ModuleFamily.mk n P j)) := congrArg ComposableArrows.arrowEquiv h'
  have e : (fun a => some (i a)) = fun a => some (j a) :=
    (Arrow.mk_inj (T := FinPtd.{u}) _ _).1 h''
  exact congrArg (ModuleFamily.mk n P) (funext fun a => Option.some_injective _ (congrFun e a))

/-- A string of families is determined by its points and its arrows. -/
theorem ext_of_toArrows {d : SimplexCategoryᵒᵖ} {S T : (nerve ModuleFamily.{u}).obj d}
    (h₁ : toOperad.app d S = toOperad.app d T) (h₂ : toArrows.app d S = toArrows.app d T) :
    S = T := by
  have hp : S ⋙ pointsFunctor = T ⋙ pointsFunctor := ULift.up_injective h₁
  have hi : S ⋙ indexFunctor = T ⋙ indexFunctor := by
    have h := congrArg ((evalArrow NFin.{u} 1).app d) h₂
    have e (U : (nerve ModuleFamily.{u}).obj d) : (evalArrow NFin.{u} 1).app d (toArrows.app d U) =
        U ⋙ indexFunctor :=
      congrArg (fun f => f.app d U) toArrows_comp_evalArrow_one
    exact (e S).symm.trans (h.trans (e T))
  have ho i : S.obj i = T.obj i := by
    have h := congrArg (fun s => edgeOfArrowVertex (((ihom Δ[1]).obj NFin.{u}).map
      (SimplexCategory.const ⦋0⦌ d.unop i).op s)) h₂
    simp only [edgeOfArrowVertex_map_toArrows] at h
    exact eq_of_indexArrow (CategoryTheory.Functor.congr_obj hp i) h
  have key {A B A' B' : ModuleFamily.{u}} (hA : A = A') (hB : B = B') (g : A ⟶ B) (g' : A' ⟶ B')
      (h : pointsFunctor.map g ≍ pointsFunctor.map g')
      (h' : indexFunctor.map g ≍ indexFunctor.map g') : g ≍ g' := by
    subst hA hB
    exact heq_of_eq (Subtype.ext (Prod.ext (eq_of_heq h) (eq_of_heq h')))
  exact CategoryTheory.Functor.hext ho fun i j f => key (ho i) (ho j) _ _
    (CategoryTheory.Functor.hcongr_hom hp f) (CategoryTheory.Functor.hcongr_hom hi f)

/-- An active natural transformation out of the pointed sets of a string of objects of the left
module operad comes from a string of families. -/
theorem exists_string {m : ℕ} (S : ComposableArrows leftModuleOperad.Pair m)
    (F : ComposableArrows FinPtd.{u} m) (α : S ⋙ operadSize ⟶ F) (hα : ∀ i c, α.app i c ≠ none) :
    ∃ T : ComposableArrows ModuleFamily.{u} m, T ⋙ pointsFunctor = S ∧ T ⋙ indexFunctor = F ∧
      ∀ i, ComposableArrows.mk₁ (indexArrow.app (T.obj i)) = ComposableArrows.mk₁ (α.app i) := by
  choose x hx using fun i c => Option.ne_none_iff_exists'.1 (hα i c)
  let X i : ModuleFamily.{u} := ⟨(F.obj i).card, S.obj i, x i⟩
  let T : ComposableArrows ModuleFamily.{u} m :=
    { obj := X
      map := fun {i j} f => ⟨(S.map f, F.map f), fun c => by
        have h := congrFun (α.naturality f) c
        have hj : α.app j = fun c' => some (x j c') := funext (hx j)
        refine Eq.trans ?_ ((h.symm.trans (congrArg (Option.bind _) hj)).trans
          Option.map_eq_bind.symm)
        exact (congrArg (fun y => Option.bind y (F.map f)) (hx i c)).symm⟩
      map_id := fun i => Subtype.ext (Prod.ext (S.map_id i) (F.map_id i))
      map_comp := fun f g => Subtype.ext (Prod.ext (S.map_comp f g) (F.map_comp f g)) }
  exact ⟨T, rfl, rfl, fun i => congrArg ComposableArrows.mk₁ (funext fun c => (hx i c).symm)⟩

/-- The arrows of the families, in the other nerve. -/
def toPointedArrows : nerve ModuleFamily.{u} ⟶ (ihom Δ[1]).obj finPointedNerve.{u} :=
  toArrows ≫ (ihom Δ[1]).map nfinIso.hom

/-- The arrows of the families are active. -/
theorem range_toPointedArrows_le :
    Subcomplex.range toPointedArrows.{u} ≤ activeArrowCategory (𝟙 finPointedNerve.{u}) := by
  refine le_sSup ?_
  rintro _ ⟨T, rfl⟩
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective T
  have h : edgeOfArrowVertex (toPointedArrows.app _ (nerveEquiv.symm X)) =
      nfinIso.hom.app (op ⦋1⦌) (ComposableArrows.mk₁ (indexArrow.app X)) :=
    (edgeOfArrowVertex_map _ _).trans (congrArg _ (edgeOfArrowVertex_toArrows X))
  change FinPointed.IsActive
    (edgeOfArrowVertex (toPointedArrows.app _ (nerveEquiv.symm X))).down.hom
  rw [h]
  rintro (_ | c) hc
  · rfl
  · exact absurd hc (Option.some_ne_none (X.index c))

/-- The active arrows of the families. -/
def toActive : nerve ModuleFamily.{u} ⟶
    (activeArrowCategory (𝟙 finPointedNerve.{u}) : SSet.{u}) :=
  Subcomplex.lift toPointedArrows range_toPointedArrows_le

/-- The strings of families are the strings of objects of the left module operad with an active
arrow. -/
theorem isPullback_toActive : IsPullback toOperad.{u} toActive lmPointed
    ((activeArrowCategory (𝟙 finPointedNerve.{u})).ι ≫ evalArrow _ 0) := by
  have hw : toOperad.{u} ≫ lmPointed =
      toActive ≫ (activeArrowCategory (𝟙 finPointedNerve.{u})).ι ≫ evalArrow _ 0 := by
    rw [toActive, Subcomplex.lift_ι_assoc, toPointedArrows, Category.assoc, map_comp_evalArrow,
      ← Category.assoc, toArrows_comp_evalArrow_zero]
    rfl
  have hb : ∀ d, Function.Bijective (((ihom Δ[1]).map nfinIso.{u}.hom).app d) := fun d =>
    (isIso_iff_bijective _).1 inferInstance
  refine IsPullback.of_forall_isPullback_app fun ⟨⟨m⟩⟩ => (Types.isPullback_iff _ _ _ _).2
    ⟨congrArg (fun f => f.app (op ⦋m⦌)) hw, fun S T h => ext_of_toArrows h.1
      ((hb _).1 (congrArg Subtype.val h.2)), fun S x h => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, ((ihom Δ[1]).map nfinIso.{u}.hom).app (op ⦋m⦌) a = x.1 := (hb _).2 x.1
  have h₀ : SSet.yonedaEquiv.symm a ≫ evalArrow NFin.{u} 0 =
      SSet.yonedaEquiv.symm (S.down ⋙ operadSize.{u} : ComposableArrows FinPtd.{u} m) := by
    refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ ?_)
    refine ((isIso_iff_bijective (nfinIso.{u}.hom.app (op ⦋m⦌))).1 inferInstance).1 ?_
    refine Eq.trans ?_ h.symm
    exact (congrArg (fun f => f.app (op ⦋m⦌) a)
      (map_comp_evalArrow nfinIso.{u}.hom 0)).symm.trans
        (congrArg ((evalArrow _ 0).app (op ⦋m⦌)) ha)
  obtain ⟨α, hα⟩ := exists_natTrans (D := FinPtd.{u}) (SSet.yonedaEquiv.symm a)
    (F₁ := SSet.yonedaEquiv (SSet.yonedaEquiv.symm a ≫ evalArrow _ 1)) h₀
    (SSet.yonedaEquiv.symm_apply_apply _).symm
  have hact : ∀ i c, α.app i c ≠ none := fun i c hc => by
    have hx := ArrowVertex.mem_largestWith_zero.1 ((activeArrowCategory (𝟙 finPointedNerve.{u})).map
      (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op x.2)
    rw [← ha, ← NatTrans.naturality_apply, edgeOfArrowVertex_map] at hx
    have hi : edgeOfArrowVertex (((ihom Δ[1]).obj NFin.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op a) = ComposableArrows.mk₁ (α.app i) := hα i
    rw [hi] at hx
    exact Option.some_ne_none c (hx (some c) hc)
  obtain ⟨T, hT, hT', hT''⟩ := exists_string S.down _ α hact
  refine ⟨T, ULift.ext _ _ hT, Subtype.ext (Eq.trans (congrArg
    (((ihom Δ[1]).map nfinIso.{u}.hom).app (op ⦋m⦌)) ?_) ha)⟩
  have : NFin.{u}.IsStrictSegal := inferInstanceAs (nerve FinPtd.{u}).IsStrictSegal
  refine SSet.yonedaEquiv.symm.injective (hom_ext_arrows (Eq.trans ?_ h₀.symm) ?_ fun v => ?_)
  · refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)
    exact (congrArg (fun f => f.app (op ⦋m⦌) T) toArrows_comp_evalArrow_zero).trans
      (congrArg (· ⋙ operadSize.{u}) hT)
  · refine (SSet.yonedaEquiv_symm_comp _ _).trans (SSet.yonedaEquiv.symm_apply_eq.2 ?_)
    exact (congrArg (fun f => f.app (op ⦋m⦌) T) toArrows_comp_evalArrow_one).trans hT'
  · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.{u}.symm.surjective v
    refine Eq.trans ?_ (hα i).symm
    exact (edgeOfArrowVertex_map_toArrows T (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)).trans (hT'' i)

end ModuleFamily

/-- **The envelope of the left module operad is the fibre product.**  The map `moduleEnvelope` is
the symmetric monoidal envelope of `LM^⊗` as it is constructed from an ∞-operad: the simplicial set
of families is isomorphic, over pointed finite sets, to the fibre product of `LM^⊗` with the active
arrows of pointed finite sets, and a family goes to the object of its points. -/
theorem exists_iso_moduleEnvelope :
    ∃ e : nerve ModuleFamily.{u} ≅ symmetricMonoidalEnvelope lmPointed,
      e.hom ≫ symmetricMonoidalEnvelope.proj lmPointed = moduleEnvelope ≫ nfinIso.hom ∧
        e.hom ≫ pullback.fst _ _ = ModuleFamily.toOperad := by
  refine ⟨ModuleFamily.isPullback_toActive.{u}.isoPullback, ?_,
    ModuleFamily.isPullback_toActive.{u}.isoPullback_hom_fst⟩
  refine (ModuleFamily.isPullback_toActive.{u}.isoPullback_hom_snd_assoc _).trans ?_
  rw [ModuleFamily.toActive, Subcomplex.lift_ι_assoc, ModuleFamily.toPointedArrows,
    Category.assoc, map_comp_evalArrow, ← Category.assoc, ModuleFamily.toArrows_comp_evalArrow_one]
  rfl

end ChainFactorization

/-
Pointed objects inherit compatibility with colimits.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Creation
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Products
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Under
import Canon.Bridge.Proofs.InfinityCat.Rectification.FibreTransport
import Canon.HigherCat.PointedMorita
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.GoodOfCompatible
import Canon.Lemmas.InfinityCat.TensorColimitsComm
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreFibration

/-!
# Pointed objects inherit compatibility with colimits

For a shape with an initial object the forgetful functor from pointed objects creates colimits
and commutes with every tensor functor in one variable up to natural equivalence.  So rows of
pointed objects are compatible with the colimits with which the rows are.

## Main results

* `InfinityCat.IsPointedObjects.isCompatibleWithColimitsOfShape`
* `HigherCat.isCompatibleRows_pointed`
* `InfinityCat.hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric`,
  `HigherCat.hasGoodRelativeTensorProducts_pointed`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {X X' : SSet.{u}} {q : X ⟶ NFin.{u}} {q' : X' ⟶ NFin.{u}} {U : X' ⟶ X}

/-- The restriction of a left fibration to fibres is a left fibration. -/
theorem isCoCartesianFibration_fibreComp (hU : IsCoCartesianFibration U)
    (hall : ∀ e, IsCoCartesianEdge U e) {S : SSet.{u}} (p : X ⟶ S) (s : S _⦋0⦌) :
    IsCoCartesianFibration (fibreComp U p s) ∧
      ∀ e, IsCoCartesianEdge (fibreComp U p s) e :=
  have sq : IsPullback (fibre (U ≫ p) s).ι (fibreComp U p s) U (fibre p s).ι :=
    isPullback_fromPreimage U (fibre p s)
  ⟨hU.of_isPullback sq, fun _ => .of_isPullback sq (hall _)⟩

/-- A map over the nerve of a category that keeps coCartesian edges commutes with associated
functors up to natural equivalence. -/
theorem areNaturallyEquivalent_fibreComp_comp {D : Type u} [Category.{0} D] {q : X ⟶ nerve D}
    (hq : IsCoCartesianFibration q)
    (hU : ∀ e, IsCoCartesianEdge (U ≫ q) e → IsCoCartesianEdge q (U.app _ e))
    {s t : (nerve D) _⦋0⦌} {f : Edge s t}
    {F : (fibre (U ≫ q) s : SSet.{u}) ⟶ fibre (U ≫ q) t}
    (hF : IsAssociatedFunctor (U ≫ q) f F) {F₀ : (fibre q s : SSet.{u}) ⟶ fibre q t}
    (hF₀ : IsAssociatedFunctor q f F₀) :
    AreNaturallyEquivalent (F ≫ fibreComp U q t) (fibreComp U q s ≫ F₀) := by
  obtain ⟨h, ⟨hh, hhc⟩, hh₀, hh₁⟩ := hF
  obtain ⟨h', ⟨hh', hhc'⟩, hh'₀, hh'₁⟩ := hF₀
  refine hq.areNaturallyEquivalent_of_transformations f.tgt_eq (G := h ≫ U)
    (G' := fibreComp U q s ▷ Δ[1] ≫ h') ⟨by rw [Category.assoc, hh], fun k => ?_⟩
    ⟨by rw [Category.assoc, hh', whiskerRight_snd_assoc], fun k => ?_⟩ ?_ ?_ ?_
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact hU _ (hhc k)
  · rw [← Category.assoc, lift_whiskerRight, const_comp]
    exact hhc' _
  · rw [← Category.assoc, hh₀, ι₀_comp_assoc, hh'₀]
    exact (Subcomplex.fromPreimage_ι (fibre q s) U).symm
  · rw [← Category.assoc, hh₁, Category.assoc, Category.assoc]
    exact congrArg (F ≫ ·) (Subcomplex.fromPreimage_ι (fibre q t) U).symm
  · rw [ι₁_comp_assoc, hh'₁, Category.assoc]

/-- A symmetric monoidal functor commutes, up to natural equivalence, with the tensor products with
fixed objects and with their images. -/
theorem exists_isTensorFunctor_fibreComp [hq : IsSymmetricMonoidal q]
    (hq' : IsSymmetricMonoidal (U ≫ q))
    (hU : ∀ e, IsCoCartesianEdge (U ≫ q) e → IsCoCartesianEdge q (U.app _ e)) {n : ℕ} {i : Fin n}
    {V : {j : Fin n // j ≠ i} → (underlying (U ≫ q) : SSet.{u}) _⦋0⦌}
    {G : (underlying (U ≫ q) : SSet.{u}) ⟶ underlying (U ≫ q)}
    (hG : IsCompatibleWithColimitsOfShape.IsTensorFunctor (U ≫ q) (NFin.rho n) (NFin.fold n) i V
      G) :
    ∃ G₀ : (underlying q : SSet.{u}) ⟶ underlying q,
      IsCompatibleWithColimitsOfShape.IsTensorFunctor q (NFin.rho n) (NFin.fold n) i
        (fun j => (fibreComp U q (NFin.pt 1)).app _ (V j)) G₀ ∧
      AreNaturallyEquivalent (fibreComp U q (NFin.pt 1) ≫ G₀) (G ≫ fibreComp U q (NFin.pt 1)) := by
  have : InnerFibration q := hq.1.1
  have : InnerFibration (U ≫ q) := hq'.1.1
  have : ∀ s, Quasicategory (fibre q s : SSet.{u}) := fun s => quasicategory_fibre q s
  have : ∀ s, Quasicategory (fibre (U ≫ q) s : SSet.{u}) := fun s => quasicategory_fibre _ s
  have hcomm : ∀ {s t : NFin.{u} _⦋0⦌} {f : Edge s t}
      {F : (fibre (U ≫ q) s : SSet.{u}) ⟶ fibre (U ≫ q) t}
      {F₀ : (fibre q s : SSet.{u}) ⟶ fibre q t}, IsAssociatedFunctor (U ≫ q) f F →
      IsAssociatedFunctor q f F₀ →
        AreNaturallyEquivalent (F ≫ fibreComp U q t) (fibreComp U q s ≫ F₀) :=
    fun hF hF₀ => areNaturallyEquivalent_fibreComp_comp hq.1 hU hF hF₀
  obtain ⟨F, T, L, hF, hT, rfl, hLi, hLj⟩ := hG
  obtain ⟨F₀, hF₀, hF₀e⟩ := hq.2 n
  obtain ⟨T₀, hT₀⟩ := hq.1.exists_isAssociatedFunctor (NFin.fold n)
  let W := fun s => fibreComp U q s
  let A : Fin n → ((fibre q (NFin.pt 1) : SSet.{u}) ⟶ fibre q (NFin.pt 1)) := fun j =>
    if hj : j = i then 𝟙 _ else SSet.const ((W (NFin.pt 1)).app _ (V ⟨j, hj⟩))
  obtain ⟨-, hQ, R, -, hε⟩ := id hF₀e
  let L₀ := Pi.lift A ≫ R
  have hL₀ : ∀ j, AreNaturallyEquivalent (L₀ ≫ F₀ j) (A j) := fun j => by
    have := (hε.comp_left (Pi.lift A)).comp_right (Pi.π _ j)
    simpa only [L₀, Category.assoc, Pi.lift_π, Category.id_comp] using this
  have hL : ∀ j, AreNaturallyEquivalent (L ≫ F j ≫ W (NFin.pt 1)) (W (NFin.pt 1) ≫ A j) :=
    fun j => by
    by_cases hj : j = i
    · subst hj
      have := hLi.comp_right (W (NFin.pt 1))
      rw [Category.assoc, Category.id_comp] at this
      refine Eq.mpr ?_ this
      simp only [A, dite_true, Category.comp_id]
    · have := (hLj ⟨j, hj⟩).comp_right (W (NFin.pt 1))
      rw [Category.assoc, const_comp] at this
      refine Eq.mpr ?_ this
      simp only [A, hj, dite_false, comp_const]
  -- the lift of the section of the Segal map commutes with the functor
  have hLL₀ : AreNaturallyEquivalent (L ≫ W (NFin.pt n)) (W (NFin.pt 1) ≫ L₀) := by
    refine .of_comp_isEquivalence hF₀e ?_
    have hc : ∀ (g : (fibre (U ≫ q) (NFin.pt 1) : SSet.{u}) ⟶ fibre q (NFin.pt n)),
        g ≫ Pi.lift F₀ = Pi.lift fun j => g ≫ F₀ j := fun g =>
      Pi.hom_ext _ _ fun j => by rw [Category.assoc, Pi.lift_π, Pi.lift_π]
    rw [hc, hc]
    refine areNaturallyEquivalent_piLift fun j => ?_
    rw [Category.assoc, Category.assoc]
    exact (((hcomm (hF j) (hF₀ j)).comp_left L
      ).symm_of_quasicategory.trans_of_quasicategory (hL j)).trans_of_quasicategory
      ((hL₀ j).comp_left (W (NFin.pt 1))).symm_of_quasicategory
  refine ⟨L₀ ≫ T₀, ⟨F₀, T₀, L₀, hF₀, hT₀, rfl, by simpa only [A, dite_true] using hL₀ i,
    fun j => by simpa only [A, j.2, dite_false] using hL₀ j⟩, ?_⟩
  have h₁ := (hcomm hT hT₀).comp_left L
  have h₂ := hLL₀.comp_right T₀
  rw [Category.assoc, Category.assoc] at h₂
  rw [Category.assoc]
  exact (h₁.trans_of_quasicategory h₂).symm_of_quasicategory

/-- A symmetric monoidal infinity-category of pointed objects is compatible with the colimits of
a shape with a strongly initial vertex with which the original one is. -/
theorem IsPointedObjects.isCompatibleWithColimitsOfShape {K : SSet.{u}} {k₀ : K _⦋0⦌}
    (hk₀ : IsStronglyInitial k₀) [hq : IsSymmetricMonoidal q] (hP : IsPointedObjects q q' U)
    (h : IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u}) q) :
    IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u}) q' := by
  obtain ⟨hq', hfun, hU, hall, -⟩ := hP
  obtain rfl := hfun.1
  have : InnerFibration q := hq.1.1
  have : InnerFibration (U ≫ q) := hq'.1.1
  have hfib := fun s => isCoCartesianFibration_fibreComp hU hall q s
  have : ∀ s, Quasicategory (fibre q s : SSet.{u}) := fun s => quasicategory_fibre q s
  have : ∀ s, Quasicategory (fibre (U ≫ q) s : SSet.{u}) := fun s => quasicategory_fibre _ s
  refine (isCompatibleWithColimitsOfShape_id_iff K _).2
    ⟨hasColimitsOfShape_of_leftFibration (hfib _).1 (hfib _).2 hk₀ (h.1 _ rfl),
      fun n i V G hG c x hc => ?_⟩
  obtain ⟨G₀, hG₀, e⟩ := exists_isTensorFunctor_fibreComp hq' hfun.2 hG
  have h₃ := ((isCompatibleWithColimitsOfShape_id_iff K q).1 h).2 n i _ _ hG₀ _ _
    (preservesColimitsOfShape_of_leftFibration (hfib (NFin.pt 1)).1 (hfib (NFin.pt 1)).2 hk₀
      (h.1 (NFin.pt 1) rfl) c x hc)
  rw [Category.assoc] at h₃
  have h₄ := (isColimitCocone_comp_iff_of_areNaturallyEquivalent e hc.choose).1 h₃
  rw [← Category.assoc] at h₄
  exact isColimitCocone_of_comp_leftFibration (hfib _).1 (hfib _).2 hk₀
    (ι₁_comp_comp_eq_const G hc.choose) h₄

/-- The infinity-category with one tensor product that comes from a symmetric monoidal one
compatible with geometric realizations has good relative tensor products. -/
theorem hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric [hq : IsSymmetricMonoidal q]
    (h : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q) {D : SSet.{u}}
    {r : D ⟶ NDelta.{u} 1} (hr : IsDeltaOfSymmetric q r) : HasGoodRelativeTensorProducts r := by
  obtain ⟨t, sq⟩ := hr
  refine hasGoodRelativeTensorProducts_of_isCompatible sq hq (fun e he => ?_) h
  have hw : ∀ (Δ : SimplexCategoryᵒᵖ) (a : D.obj Δ),
      q.app Δ (t.app Δ a) = (NDelta.cut.{u} 1).app Δ (r.app Δ a) :=
    fun Δ a => congrArg (fun φ => φ.app Δ a) sq.w
  have hr : IsCoCartesianFibration r := .of_isPullback sq hq.1
  obtain ⟨e₀, hs₀, hq₀, he₀⟩ := hq.1.2 (t.app _ (D.δ 1 e)) ((NDelta.cut.{u} 1).app _ (r.app _ e))
    (by rw [← hw, ← δ_naturality_apply, ← δ_naturality_apply])
  obtain ⟨e', he't, he'r⟩ := exists_app_of_isPullback sq (Δ := op ⦋1⦌) e₀ (r.app _ e) hq₀
  have hs : D.δ 1 e' = D.δ 1 e := by
    apply app_ext_of_isPullback sq
    · rw [δ_naturality_apply, he't, hs₀]
    · rw [δ_naturality_apply, δ_naturality_apply, he'r]
  exact isCoCartesianEdge_app_of_exists t hr.1 hq.1.1 he hs he'r
    (.of_isPullback sq (he't.symm ▸ he₀)) (he't.symm ▸ he₀)

/-- The nerve of the opposite of the simplex category has a strongly initial vertex, the
point. -/
theorem exists_isStronglyInitial_nDelta :
    ∃ k₀ : (NDelta.{u} 1) _⦋0⦌, IsStronglyInitial k₀ := by
  let X : (DeltaN.{u} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋0⦌)
  have hX : IsInitial X := IsInitial.ofUniqueHom
    (fun Y => (show Y.unop ⟶ X.unop from fun k => SimplexCategory.const _ _ 0).op)
    (fun Y f => Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _))
  exact ⟨nerveEquiv.symm X, fun n σ hσ => nerve_boundary_extension_of_isInitial hX n σ hσ⟩

end InfinityCat

namespace HigherCat

open InfinityCat

variable {m : ℕ}

/-- Rows of pointed objects are compatible with the colimits of a shape with a strongly initial
vertex with which the rows are. -/
theorem isCompatibleRows_pointed {K : SSet.{u}} {k₀ : K _⦋0⦌} (hk₀ : IsStronglyInitial k₀)
    {𝒱 𝒱' : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {π' : 𝒱' ⟶ (Functor.const _).obj NFin.{u}}
    {U : 𝒱' ⟶ 𝒱} (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    (hU : ∀ l, IsPointedObjects (π.app l) (π'.app l) (U.app l)) (h : IsCompatibleRows K π) :
    IsCompatibleRows K π' := by
  let o := op (zeroIndex m)
  have := hπ o
  refine ⟨(hU o).isCompatibleWithColimitsOfShape hk₀ h.1, fun l => ?_⟩
  obtain ⟨G₀, hG₀, hG₀K⟩ := h.2 l
  have e : 𝒱'.map (toZero l).op ≫ π'.app (op l) = π'.app o :=
    (π'.naturality (toZero l).op).trans (Category.comp_id _)
  have hfib : ∀ l, ∀ (U' : 𝒱'.obj l ⟶ 𝒱.obj l), IsCoCartesianFibration U' →
      (∀ e, IsCoCartesianEdge U' e) → U' ≫ π.app l = π'.app l →
      ∃ W : (underlying (π'.app l) : SSet.{u}) ⟶ underlying (π.app l),
        W ≫ (underlying (π.app l)).ι = (underlying (π'.app l)).ι ≫ U' ∧
          IsCoCartesianFibration W ∧ ∀ e, IsCoCartesianEdge W e := fun l U' hU' hall hl => by
    rw [← hl]
    exact ⟨fibreComp U' (π.app l) (NFin.pt 1), Subcomplex.fromPreimage_ι _ _,
      isCoCartesianFibration_fibreComp hU' hall _ _⟩
  obtain ⟨W₀, hW₀, hW₀f, hW₀a⟩ :=
    hfib o _ (hU o).2.2.1 (hU o).2.2.2.1 (hU o).2.1.1
  obtain ⟨W, hW, hWf, hWa⟩ :=
    hfib (op l) _ (hU (op l)).2.2.1 (hU (op l)).2.2.2.1 (hU (op l)).2.1.1
  let G : (underlying (π'.app o) : SSet.{u}) ⟶ underlying (π'.app (op l)) :=
    Subcomplex.lift ((underlying (π'.app o)).ι ≫ 𝒱'.map (toZero l).op)
      (range_le_fibre _ _ _ (by rw [Category.assoc, e, fibre_ι_comp]))
  have hG : G ≫ (underlying (π'.app (op l))).ι =
      (underlying (π'.app o)).ι ≫ 𝒱'.map (toZero l).op := Subcomplex.lift_ι _ _
  refine ⟨G, hG, ?_⟩
  have hsq : G ≫ W = W₀ ≫ G₀ := by
    rw [← cancel_mono (underlying (π.app (op l))).ι, Category.assoc, hW, ← Category.assoc, hG,
      Category.assoc, Category.assoc, hG₀, ← Category.assoc W₀, hW₀, Category.assoc,
      U.naturality]
  have : InnerFibration (π'.app o) := (hU o).1.1.1
  have : InnerFibration (π.app o) := (hπ o).1.1
  exact preservesColimitsOfShape_of_square hW₀f hW₀a hk₀
    (h.1.1 _ rfl) hWf hWa hsq hG₀K

/-- The row at `(0, …, 0)` of pointed objects has good relative tensor products if the rows are
compatible with geometric realizations. -/
theorem hasGoodRelativeTensorProducts_pointed
    {𝒱 𝒱' : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {π' : 𝒱' ⟶ (Functor.const _).obj NFin.{u}}
    {U : 𝒱' ⟶ 𝒱} (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    (hU : ∀ l, IsPointedObjects (π.app l) (π'.app l) (U.app l))
    (h : IsCompatibleRows (nerve (DeltaCat.{u} 1)ᵒᵖ) π) {D : SSet.{u}} {r : D ⟶ NDelta.{u} 1}
    (hr : IsDeltaOfSymmetric (π'.app (op (zeroIndex m))) r) :
    HasGoodRelativeTensorProducts r := by
  obtain ⟨k₀, hk₀⟩ := exists_isStronglyInitial_nDelta.{u}
  have := (hU (op (zeroIndex m))).1
  exact hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric
    (isCompatibleRows_pointed hk₀ hπ hU h).1 hr

end HigherCat

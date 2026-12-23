import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineSections
import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# Homotopy invariance

Let `q : X ⟶ Y` have a section, let `q^!` be a shift of `q^*`, and let `q_* q^*` fix the direct
images of the shifted units at the points. Then `q^*` is fully faithful. For `A¹ × Y ⟶ Y` the
last condition follows by base change from the single isomorphism `f_* f^* 1 ≅ 1` on the affine
line over the point.

## Main results

* `ClassicalLanglands.ProperComparison.Operations.isIso_starAdj_unit`
* `ClassicalLanglands.ProperComparison.Operations.isIso_starAdj_unit_affineLine`
* `ClassicalLanglands.ProperComparison.Operations.nonempty_star_push_unit_iso`: that isomorphism
  from the maps between the shifts of `f^* 1`.
* `ClassicalLanglands.ProperComparison.Operations.nonempty_bang_iso_push_line_of_point`: the
  comparison for every projective line over a variety from facts at the point and on `A¹`.
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry

noncomputable section

namespace ClassicalLanglands.ProperComparison.Operations

variable {k : Type u} [Field k] {X Y : SmoothVariety k}
  {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)] [∀ X, HasShift (H X) ℤ]
  [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)

/-- The unit of `q^* ⊣ q_*` is a split monomorphism when `q` has a section. -/
theorem isSplitMono_starAdj_unit_app (q : X ⟶ Y) {s : Y ⟶ X} (hs : s ≫ q = 𝟙 Y) (M : H Y) :
    IsSplitMono ((O.starAdj q).unit.app M) := by
  let i : O.star q ⋙ O.star s ≅ 𝟭 _ :=
    (O.starComp s q).some ≪≫ eqToIso (congrArg O.star hs) ≪≫ (O.star_id Y).some
  refine IsSplitMono.mk' ⟨i.inv.app _ ≫ (O.star s).map ((O.starAdj q).counit.app _) ≫
    i.hom.app M, ?_⟩
  have h := i.inv.naturality ((O.starAdj q).unit.app M)
  dsimp at h ⊢
  rw [reassoc_of% h, ← Functor.map_comp_assoc, (O.starAdj q).left_triangle_components M,
    CategoryTheory.Functor.map_id]
  simp

variable (q : X ⟶ Y) {s : Y ⟶ X} (hs : s ≫ q = 𝟙 Y) {n : ℤ}
  (e : shiftFunctor (H Y) n ⋙ O.star q ≅ O.pull q)

include hs in
/-- At the direct image of a shifted unit the unit is invertible as soon as `q_* q^*` fixes it. -/
theorem isIso_starAdj_unit_app_push_unit (y : point ⟶ Y) (m : ℤ)
    (c : (O.star q ⋙ O.push q).obj ((O.push y).obj (O.unitObject⟦m⟧)) ≅
      (O.push y).obj (O.unitObject⟦m⟧)) :
    IsIso ((O.starAdj q).unit.app ((O.push y).obj (O.unitObject⟦m⟧))) := by
  let A := O.unitObject⟦m⟧
  let η := (O.starAdj q).unit.app ((O.push y).obj A)
  have := O.isSplitMono_starAdj_unit_app q hs ((O.push y).obj A)
  by_cases hA : IsZero A
  · exact ⟨0, ((O.push y).map_isZero hA).eq_of_src _ _,
      (((O.push y).map_isZero hA).of_iso c).eq_of_src _ _⟩
  have := (O.pushFullyFaithful_of_isClosedImmersion y).full
  have := (O.pushFullyFaithful_of_isClosedImmersion y).faithful
  obtain ⟨g, hg⟩ := (O.push y).map_surjective (η ≫ c.hom)
  have hg₀ : g ≠ 0 := fun hg₀ => by
    have : η = 0 := (cancel_mono c.hom).1 (by rw [← hg, hg₀, Functor.map_zero, zero_comp])
    refine hA ((IsZero.iff_id_eq_zero A).2 ((O.push y).map_injective ?_))
    rw [CategoryTheory.Functor.map_id, Functor.map_zero]
    have h := IsSplitMono.id η
    generalize retraction η = r at h
    rw [this, zero_comp] at h
    exact h.symm
  have := O.isIso_of_ne_zero m g hg₀
  have : IsIso (η ≫ c.hom) := hg ▸ inferInstance
  exact IsIso.of_isIso_comp_right η c.hom

/-- The left adjoint of `q^*` given by `e`. -/
def shiftedBangAdj : O.bang q ⋙ shiftFunctor (H Y) n ⊣ O.star q :=
  ((O.bangAdj q).comp (shiftEquiv' (H Y) n (-n) (add_neg_cancel n)).toAdjunction).ofNatIsoRight
    (Functor.isoWhiskerLeft _ e.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (shiftEquiv' (H Y) n (-n) (add_neg_cancel n)).counitIso _ ≪≫
        Functor.leftUnitor _)

include hs e in
/-- **Homotopy invariance from the fibres.** -/
theorem isIso_starAdj_unit
    (hfib : ∀ (y : point ⟶ Y) (m : ℤ), Nonempty
      ((O.star q ⋙ O.push q).obj ((O.push y).obj (O.unitObject⟦m⟧)) ≅
        (O.push y).obj (O.unitObject⟦m⟧))) :
    IsIso (O.starAdj q).unit := by
  have hpt : ∀ (y : point ⟶ Y) (N : H point),
      IsIso ((O.starAdj q).unit.app ((O.push y).obj N)) := fun y N =>
    O.isIso_app_push_point _ y
      (fun m => O.isIso_starAdj_unit_app_push_unit q hs y m (hfib y m).some) N
  let adj := (O.starAdj q).comp (O.shiftedBangAdj q e)
  let θ := (conjugateEquiv Adjunction.id adj).symm (O.starAdj q).unit
  have hθ : ∀ y : point ⟶ Y, IsIso (Functor.whiskerRight θ (O.star y)) := fun y => by
    have : IsIso (conjugateEquiv (Adjunction.id.comp (O.starAdj y)) (adj.comp (O.starAdj y))
        (Functor.whiskerRight θ (O.star y))) := by
      rw [conjugateEquiv_whiskerRight, Equiv.apply_symm_apply]
      have : ∀ N, IsIso ((Functor.whiskerLeft (O.push y) (O.starAdj q).unit).app N) := hpt y
      exact NatIso.isIso_of_isIso_app _
    exact conjugateEquiv_of_iso (Adjunction.id.comp (O.starAdj y)) (adj.comp (O.starAdj y)) _
  have : IsIso θ := by
    have : ∀ M, IsIso (θ.app M) := fun M => by
      obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle (θ.app M)
      exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 (O.isZero_of_point C fun y =>
        Triangle.isZero₃_of_isIso₁ _ ((O.star y).map_distinguished _ hT)
          (have := hθ y
           inferInstanceAs (IsIso ((Functor.whiskerRight θ (O.star y)).app M))))
    exact NatIso.isIso_of_isIso_app _
  rw [← (conjugateEquiv Adjunction.id adj).apply_symm_apply (O.starAdj q).unit]
  infer_instance

/-- **Homotopy invariance for an affine line over a variety**, from the affine line over the
point. -/
theorem isIso_starAdj_unit_affineLine (Y : SmoothVariety k) {n : ℤ}
    (e : shiftFunctor (H Y) n ⋙ O.star (pullbackSnd (toPoint affineLineVariety) (toPoint Y)) ≅
      O.pull (pullbackSnd (toPoint affineLineVariety) (toPoint Y)))
    (e₀ : shiftFunctor (H point) n ⋙ O.star (toPoint affineLineVariety) ≅
      O.pull (toPoint affineLineVariety))
    (h₁ : Nonempty
      ((O.star (toPoint affineLineVariety) ⋙ O.push (toPoint affineLineVariety)).obj O.unitObject ≅
        O.unitObject)) :
    IsIso (O.starAdj (pullbackSnd (toPoint affineLineVariety) (toPoint Y))).unit := by
  let q := pullbackSnd (toPoint (affineLineVariety (k := k))) (toPoint Y)
  let f := toPoint (affineLineVariety (k := k))
  let z : point ⟶ affineLineVariety (k := k) := ObjectProperty.homMk (Over.homMk
    (Spec.map (CommRingCat.ofHom (MvPolynomial.eval fun _ : Fin 1 => (0 : k)))) (by
      refine (Spec.map_comp _ _).symm.trans ?_
      rw [show CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k)) ≫
        CommRingCat.ofHom (MvPolynomial.eval fun _ : Fin 1 => (0 : k)) = 𝟙 (CommRingCat.of k) from
          CommRingCat.hom_ext (RingHom.ext fun a => MvPolynomial.eval_C a)]
      exact Spec.map_id _))
  obtain ⟨s, -, hs⟩ := exists_lift f (toPoint Y) (toPoint Y ≫ z) (𝟙 Y) (hom_ext_point _ _)
  refine O.isIso_starAdj_unit q hs e fun y m => ?_
  obtain ⟨y', hy₁, hy₂⟩ := exists_lift f (toPoint Y) (𝟙 _) (f ≫ y) (hom_ext_point _ _)
  have hy : y ≫ toPoint Y = 𝟙 point := hom_ext_point _ _
  have hsq : IsPullback (toSchemeHom y') (toSchemeHom f) (toSchemeHom q) (toSchemeHom y) := by
    refine IsPullback.of_right ?_ (congrArg toSchemeHom hy₂)
      (isPullback_pullbackVariety f (toPoint Y))
    rw [show toSchemeHom y' ≫ toSchemeHom (pullbackFst f (toPoint Y)) = 𝟙 _ from
      congrArg toSchemeHom hy₁]
    rw [show toSchemeHom y ≫ toSchemeHom (toPoint Y) = 𝟙 _ from congrArg toSchemeHom hy]
    exact IsPullback.of_id_fst
  let T := O.star q ⋙ O.push q
  let T₀ := O.star f ⋙ O.push f
  -- the fibre of `q_* q^*` at the point
  have hT : ∀ A : H point, Nonempty (T.obj ((O.push y).obj (A⟦n⟧)) ≅
      (O.push y).obj (T₀.obj (A⟦n⟧))) := fun A =>
    ⟨(O.push q).mapIso ((O.star q).mapIso (((O.push y).commShiftIso n).app A) ≪≫
        e.app ((O.push y).obj A) ≪≫ ((O.baseChange f y' y q hsq.flip).some.app A)) ≪≫
      (O.nonempty_pushComp_eq y' q hy₂).some.app _ ≪≫ ((O.pushComp f y).some.app _).symm ≪≫
        (O.push y).mapIso ((O.push f).mapIso (e₀.app A).symm)⟩
  let A := O.unitObject⟦m - n⟧
  let i : O.unitObject⟦m⟧ ≅ A⟦n⟧ :=
    (shiftFunctorAdd' (H point) (m - n) n m (by lia)).app _
  exact ⟨T.mapIso ((O.push y).mapIso i) ≪≫ (hT A).some ≪≫
    (O.push y).mapIso (T₀.mapIso i.symm ≪≫ (T₀.commShiftIso m).app O.unitObject ≪≫
      (shiftFunctor (H point) m).mapIso h₁.some)⟩

/-- Over the point `f_* f^*` fixes the unit when `f^*` is bijective on the maps from its
shifts. -/
theorem nonempty_star_push_unit_iso (f : X ⟶ point)
    (h : ∀ m : ℤ, Function.Bijective
      (fun g : O.unitObject⟦m⟧ ⟶ O.unitObject => (O.star f).map g)) :
    Nonempty ((O.star f ⋙ O.push f).obj O.unitObject ≅ O.unitObject) := by
  let η := (O.starAdj f).unit.app O.unitObject
  have hη : ∀ m : ℤ, Function.Bijective (fun g : O.unitObject⟦m⟧ ⟶ O.unitObject => g ≫ η) :=
    fun m => by
      have e : (fun g : O.unitObject⟦m⟧ ⟶ O.unitObject => g ≫ η) =
          fun g => (O.starAdj f).homEquiv _ _ ((O.star f).map g) :=
        funext fun g => ((O.starAdj f).unit.naturality g).trans
          ((O.starAdj f).homEquiv_unit _ _ _).symm
      exact e ▸ ((O.starAdj f).homEquiv _ _).bijective.comp (h m)
  obtain ⟨C, b, d, hT⟩ := distinguished_cocone_triangle η
  -- no shift of the unit maps to the cone
  let Q : ObjectProperty (H point) := fun Z => ∀ (m : ℤ) (v : O.unitObject⟦m⟧ ⟶ Z), v = 0
  have hC : Q C := fun m v => by
    let i : (O.unitObject⟦m - 1⟧)⟦(1 : ℤ)⟧ ≅ O.unitObject⟦m⟧ :=
      ((shiftFunctorAdd' (H point) (m - 1) 1 m (by lia)).app _).symm
    obtain ⟨g, hg⟩ := (shiftFunctor (H point) (1 : ℤ)).map_surjective (i.hom ≫ v ≫ d)
    have hd : d ≫ η⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
    have hg₀ : g ≫ η = 0 := (shiftFunctor (H point) (1 : ℤ)).map_injective (by
      rw [Functor.map_comp, hg, Category.assoc, Category.assoc, hd, comp_zero, comp_zero,
        Functor.map_zero])
    rw [(hη _).1 (hg₀.trans zero_comp.symm), Functor.map_zero] at hg
    have hv : v ≫ d = 0 := (cancel_epi i.hom).1 (hg.symm.trans comp_zero.symm)
    obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₃ _ hT v hv
    obtain ⟨g', hg'⟩ := (hη m).2 u
    have hb : η ≫ b = 0 := comp_distTriang_mor_zero₁₂ _ hT
    refine hu.trans (show u ≫ b = 0 from ?_)
    rw [← hg']
    exact (Category.assoc g' η b).trans ((congrArg (g' ≫ ·) hb).trans comp_zero)
  have : Q.IsStableUnderShift ℤ := ⟨fun a => ⟨fun Z hZ m v => by
    let i : (O.unitObject⟦m - a⟧)⟦a⟧ ≅ O.unitObject⟦m⟧ :=
      ((shiftFunctorAdd' (H point) (m - a) a m (by lia)).app _).symm
    obtain ⟨g, hg⟩ := (shiftFunctor (H point) a).map_surjective (i.hom ≫ v)
    rw [hZ _ g, Functor.map_zero] at hg
    exact (cancel_epi i.hom).1 (hg.symm.trans comp_zero.symm)⟩⟩
  have : (ObjectProperty.leftOrthogonal Q).IsTriangulated := inferInstance
  have hC₀ : IsZero C := (IsZero.iff_id_eq_zero C).2 (O.prop_point (ObjectProperty.leftOrthogonal Q)
    (fun Z g hZ => (cancel_epi ((shiftFunctorZero (H point) ℤ).hom.app _)).1
      ((hZ 0 _).trans comp_zero.symm)) C (𝟙 C) hC)
  have : IsIso η := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hC₀
  exact ⟨(asIso η).symm⟩

/-- **The comparison for a projective line over a variety, from facts at the point.** Besides the
detection of zero by `x^!` it needs `p^!` to be a shift of `p^*` for the projections of the lines,
no maps between different shifts of the unit, and `f^*` bijective on the maps from its shifts for
the affine line over the point. -/
theorem nonempty_bang_iso_push_line_of_point
    (hpull : ∀ {Z : SmoothVariety k} (M : H Z),
      (∀ x : point ⟶ Z, IsZero ((O.pull x).obj M)) → IsZero M)
    (hpt : ∀ m : ℤ, m ≠ 0 → ∀ g : O.unitObject ⟶ O.unitObject⟦m⟧, g = 0) {n : ℤ} (hn : n ≠ 0)
    (e₁ : ∀ Y, Nonempty (shiftFunctor (H Y) n ⋙
      O.star (pullbackSnd (toPoint lineVariety) (toPoint Y)) ≅
        O.pull (pullbackSnd (toPoint lineVariety) (toPoint Y))))
    (e₂ : ∀ Y, Nonempty (shiftFunctor (H Y) n ⋙
      O.star (pullbackSnd (toPoint affineLineVariety) (toPoint Y)) ≅
        O.pull (pullbackSnd (toPoint affineLineVariety) (toPoint Y))))
    (e₀ : shiftFunctor (H point) n ⋙ O.star (toPoint affineLineVariety) ≅
      O.pull (toPoint affineLineVariety))
    (hA : ∀ m : ℤ, Function.Bijective
      (fun g : O.unitObject⟦m⟧ ⟶ O.unitObject => (O.star (toPoint affineLineVariety)).map g))
    (Y : SmoothVariety k) :
    Nonempty (O.bang (pullbackSnd (toPoint lineVariety) (toPoint Y)) ≅
      O.push (pullbackSnd (toPoint lineVariety) (toPoint Y))) := by
  have := O.isIso_starAdj_unit_affineLine Y (e₂ Y).some e₀
    (O.nonempty_star_push_unit_iso _ hA)
  let ff :=
    (O.starAdj (pullbackSnd (toPoint affineLineVariety) (toPoint Y))).fullyFaithfulLOfIsIsoUnit
  have := ff.full
  have := ff.faithful
  exact O.nonempty_bang_iso_push_line hpull hpt Y hn (e₁ Y).some

end ClassicalLanglands.ProperComparison.Operations

import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.LineComparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.SupportCover
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.SupportedComparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.SupportedImmersion

/-!
# The comparison on a support that is closed over the target

If the support stays a closed subscheme of the target, `f_! ⟶ f_*` is invertible on the objects
supported there: over small opens of the target the support lies in an open that immerses into a
product with projective lines, so the two functors are isomorphic on the objects supported there,
and the point criterion applies.

## Main results

* `ClassicalLanglands.ProperComparison.Operations.isIso_app_of_isClosedImmersion_comp`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ClassicalLanglands.ProperComparison.Operations

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
  {X Y : SmoothVariety k}

/-- **Supports closed over the target.** If `Z` is closed in `X` and in `Y`, a natural
`f_! ⟶ f_*` invertible at the points is invertible on the objects supported in `Z`. -/
theorem isIso_app_of_isClosedImmersion_comp
    (hline : ∀ Y : SmoothVariety k, Nonempty
      (O.bang (pullbackSnd (toPoint lineVariety) (toPoint Y)) ≅
        O.push (pullbackSnd (toPoint lineVariety) (toPoint Y))))
    (f : X ⟶ Y) {Z : Scheme.{u}} (i : Z ⟶ X.obj.left) [IsClosedImmersion (i ≫ toSchemeHom f)]
    {U : X.obj.left.Opens} (hU : (U : Set X.obj.left)ᶜ = Set.range i)
    (θ : O.bang f ⟶ O.push f)
    (hθ : ∀ (x : point ⟶ X) (N : H point), IsIso (θ.app ((O.push x).obj N)))
    {M : H X} (hM : O.vanishesOn X U M) : IsIso (θ.app M) := by
  have cover := fun s : Y.obj.left => exists_isImmersion_lineProduct_of_support Y.obj.hom
    (toSchemeHom f) i (fun Q t => O.IsComparable t) (O.isComparable_projectiveLine hline)
    (fun Q R q r hq hr => hq.prod O hr) s
  choose W Ω hΩW Q t g hsW hW hΩ hZ hC ht hg hgfst hgclosed using cover
  refine O.isIso_of_cover W (fun p => ⟨p, hsW p⟩) _ fun s => ?_
  obtain ⟨hsmooth, -, hQ⟩ := hC s
  have := ht s
  let Ωv := restrictOpen X (Ω s)
  let Wv := restrictOpen Y (W s)
  let U' := toSchemeHom (openInclusion X (Ω s)) ⁻¹ᵁ U
  let ι' := (O.vanishesOn Ωv U').ι
  let fΩ : Ωv ⟶ Wv := restrictHom f (W s) (Ω s) (hΩW s)
  -- inside the preimage the open misses no point of the support
  have hcov : ∀ p ∈ toSchemeHom f ⁻¹ᵁ W s, p ∈ U ∨ p ∈ Ω s := fun p hp => by
    by_cases h : p ∈ U
    · exact Or.inl h
    · obtain ⟨z, rfl⟩ := hU.le h
      exact Or.inr ((hZ s).ge hp)
  -- the two functors over `W` are isomorphic on the supported objects of `Ω`
  have h₀ : Nonempty (ι' ⋙ O.bang fΩ ≅ ι' ⋙ O.push fΩ) := by
    let Pv : SmoothVariety k := pullbackVariety (toPoint (properVariety (t s))) (toPoint Wv)
    let q : Pv ⟶ Wv := pullbackSnd (toPoint (properVariety (t s))) (toPoint Wv)
    obtain ⟨eq⟩ := hQ q _ (isPullback_pullbackVariety (toPoint (properVariety (t s))) (toPoint Wv))
    let σ : pullback ((W s).ι ≫ Y.obj.hom) (t s) ⟶ Pv.obj.left :=
      (pullbackSymmetry ((W s).ι ≫ Y.obj.hom) (t s)).hom
    have : IsIso σ := inferInstanceAs (IsIso (pullbackSymmetry ((W s).ι ≫ Y.obj.hom) (t s)).hom)
    have hσ : σ ≫ toSchemeHom q = pullback.fst ((W s).ι ≫ Y.obj.hom) (t s) :=
      pullbackSymmetry_hom_comp_snd _ _
    have hgw : (g s ≫ σ) ≫ toSchemeHom q = (toSchemeHom f).resLE (W s) (Ω s) (hΩW s) :=
      (Category.assoc _ _ _).trans ((congrArg (g s ≫ ·) hσ).trans (hgfst s))
    let g' : Ωv ⟶ Pv := ObjectProperty.homMk (Over.homMk (g s ≫ σ) (by
      rw [← Over.w q.hom, ← Category.assoc]
      exact (congrArg (· ≫ Wv.obj.hom) hgw).trans (Over.w fΩ.hom)))
    have hg' : g' ≫ q = fΩ := ObjectProperty.hom_ext _ (Over.OverMorphism.ext hgw)
    have := hg s
    have : IsImmersion (toSchemeHom g') := inferInstanceAs (IsImmersion (g s ≫ σ))
    have hclosed : IsClosed (toSchemeHom g' '' (U' : Set Ωv.obj.left)ᶜ) := by
      have := hgclosed s
      have hc : IsClosedImmersion (((i ∣_ Ω s) ≫ g s) ≫ σ) := inferInstance
      convert (Scheme.Hom.isClosedEmbedding (((i ∣_ Ω s) ≫ g s) ≫ σ)).isClosed_range using 1
      ext p
      refine ⟨fun ⟨x, hx, hxp⟩ => ?_, ?_⟩
      · obtain ⟨z, hz⟩ : (x : Ω s).1 ∈ Set.range i := hU.le hx
        let z' : (i ⁻¹ᵁ Ω s).toScheme := ⟨z, show i z ∈ Ω s from hz ▸ (x : Ω s).2⟩
        have hz' : (i ∣_ Ω s) z' = x :=
          Subtype.ext ((morphismRestrict_base_coe i (Ω s) z').trans hz)
        exact ⟨z', (congrArg (g s ≫ σ) hz').trans hxp⟩
      · rintro ⟨z, rfl⟩
        exact ⟨(i ∣_ Ω s) z, hU.ge ⟨_, (morphismRestrict_base_coe i (Ω s) z).symm⟩, rfl⟩
    obtain ⟨ek⟩ := O.nonempty_bangIsoPush_of_isImmersion g' U' hclosed
    exact ⟨Functor.isoWhiskerLeft ι' (O.nonempty_bangComp_eq g' q hg').some.symm ≪≫
      Functor.isoWhiskerRight ek (O.bang q) ≪≫ Functor.isoWhiskerLeft (ι' ⋙ O.push g') eq ≪≫
      Functor.isoWhiskerLeft ι' (O.nonempty_pushComp_eq g' q hg').some⟩
  obtain ⟨e₀⟩ := h₀
  let jΩ := openInclusion X (Ω s)
  let pre := toSchemeHom f ⁻¹ᵁ W s
  let d : Ωv ⟶ restrictOpen X pre := restrictLE X (hΩW s)
  have hd : d ≫ openInclusion X pre = jΩ := restrictLE_comp X (hΩW s)
  have hdf : d ≫ restrictHom f (W s) pre le_rfl = fΩ :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Scheme.Hom.map_resLE _ _ (hΩW s)))
  have : IsImmersion (toSchemeHom d) := inferInstanceAs (IsImmersion (X.obj.left.homOfLE (hΩW s)))
  obtain ⟨ed⟩ := O.nonempty_bangIsoPush_of_isImmersion d U' (by
    refine (congrArg IsClosed ?_).mpr ((U.isOpen.preimage pre.ι.continuous).isClosed_compl)
    refine Set.ext fun (p : pre) => ?_
    refine ⟨fun ⟨x, hx, hxp⟩ hp => hx ?_, fun hp => ?_⟩
    · show (Ω s).ι x ∈ U
      rw [← hxp] at hp
      have he : pre.ι (toSchemeHom d x) = (Ω s).ι x :=
        congrArg (fun m : Ωv ⟶ X => toSchemeHom m x) hd
      rw [← he]
      exact hp
    · rcases hcov p.1 p.2 with h | h
      · exact (hp h).elim
      · exact ⟨(⟨p.1, h⟩ : Ω s), hp, Subtype.ext
          (congrArg (fun m : Ωv ⟶ X => toSchemeHom m (⟨p.1, h⟩ : Ω s)) hd)⟩)
  have := O.isIso_openAdj_counit (openInclusion X pre)
  have := O.isIso_openAdj_counit (openInclusion Y (W s))
  let eF : (ι' ⋙ O.push jΩ) ⋙ O.bang f ⋙ O.pull (openInclusion Y (W s)) ≅ ι' ⋙ O.push fΩ :=
    Functor.isoWhiskerLeft (ι' ⋙ O.push jΩ) (O.nonempty_bang_pull f (W s)).some ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerRight (Functor.isoWhiskerLeft ι'
        (O.nonempty_pushComp_eq d _ hd).some.symm) _ ≪≫
        Functor.isoWhiskerLeft (ι' ⋙ O.push d) (asIso (O.openAdj (openInclusion X pre)).counit))
        (O.bang (restrictHom f (W s) pre le_rfl)) ≪≫
      Functor.isoWhiskerRight ed.symm _ ≪≫
      Functor.isoWhiskerLeft ι' (O.nonempty_bangComp_eq d _ hdf).some ≪≫ e₀
  let eG : (ι' ⋙ O.push jΩ) ⋙ O.push f ⋙ O.pull (openInclusion Y (W s)) ≅ ι' ⋙ O.push fΩ :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft ι' ((O.pushComp jΩ f).some ≪≫
      (O.nonempty_pushComp_eq fΩ (openInclusion Y (W s))
        (restrictHom_comp f _ _ (hΩW s))).some.symm))
        _ ≪≫
      Functor.isoWhiskerLeft (ι' ⋙ O.push fΩ) (asIso (O.openAdj (openInclusion Y (W s))).counit)
  let τ := Functor.whiskerLeft (ι' ⋙ O.push jΩ)
    (Functor.whiskerRight θ (O.pull (openInclusion Y (W s))))
  have : IsIso τ := O.isIso_of_points fΩ eF eG τ fun x hx N => by
    have : IsIso (θ.app ((O.push jΩ).obj ((O.push x).obj N))) :=
      (NatTrans.isIso_app_iff_of_iso θ ((O.pushComp x jΩ).some.app N)).2 (hθ _ N)
    exact inferInstanceAs (IsIso ((O.pull _).map (θ.app ((O.push jΩ).obj ((O.push x).obj N)))))
  -- the unit to the part on `Ω` is invertible over `W`
  let MΩ := (O.pull jΩ).obj M
  have : IsIso ((O.pull (openInclusion Y (W s))).map (θ.app ((O.push jΩ).obj MΩ))) :=
    inferInstanceAs (IsIso (τ.app ⟨MΩ, O.vanishesOn_pull jΩ hM⟩))
  let u := (O.openAdj jΩ).unit.app M
  obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle u
  have hC : O.vanishesOn X pre C := by
    refine O.vanishesOn_of_le_iSup (U := fun b : Bool => cond b U (Ω s))
      (fun p hp => (hcov p hp).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩) fun b => ?_
    cases b
    · refine Triangle.isZero₃_of_isIso₁ _ ((O.pull _).map_distinguished _ hT) ?_
      have := O.isIso_openAdj_counit jΩ
      have : IsIso ((O.pull jΩ).map u ≫ (O.openAdj jΩ).counit.app MΩ) := by
        rw [(O.openAdj jΩ).left_triangle_components M]; exact IsIso.id _
      exact IsIso.of_isIso_comp_right ((O.pull jΩ).map u) ((O.openAdj jΩ).counit.app MΩ)
    · exact Triangle.isZero₃_of_isIso₁ _ ((O.pull _).map_distinguished _ hT)
        ⟨0, hM.eq_of_src _ _,
          (O.vanishesOn_push jΩ (O.vanishesOn_pull jΩ hM)).eq_of_src _ _⟩
  have : IsIso ((O.pull (openInclusion Y (W s))).map ((O.bang f).map u)) :=
    (Triangle.isZero₃_iff_isIso₁ _ ((O.pull _).map_distinguished _
      ((O.bang f).map_distinguished _ hT))).1 (O.vanishesOn_bang f hC)
  have : IsIso ((O.pull (openInclusion Y (W s))).map ((O.push f).map u)) :=
    (Triangle.isZero₃_iff_isIso₁ _ ((O.pull _).map_distinguished _
      ((O.push f).map_distinguished _ hT))).1 (O.vanishesOn_push f hC)
  have : IsIso ((O.pull (openInclusion Y (W s))).map (θ.app M) ≫
      (O.pull (openInclusion Y (W s))).map ((O.push f).map u)) := by
    rw [← Functor.map_comp, ← θ.naturality, Functor.map_comp]
    exact IsIso.comp_isIso' ‹_› ‹_›
  exact IsIso.of_isIso_comp_right _ ((O.pull (openInclusion Y (W s))).map ((O.push f).map u))

end ClassicalLanglands.ProperComparison.Operations

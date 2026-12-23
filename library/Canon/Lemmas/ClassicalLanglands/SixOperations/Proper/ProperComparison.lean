import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.Generation
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProperImage

/-!
# Proper maps: `f_! ≅ f_*`

From the formal properties of the operations on holonomic complexes and the isomorphism for the
projections `P¹ × Y ⟶ Y`, the natural map `f_! ⟶ f_*` which is invertible at points is invertible
for every proper `f`: by induction on the support, Chow's lemma replaces an object near a generic
point of its support by a direct image from a product with projective lines of an object whose
support is closed over the target.

## Main results

* `ClassicalLanglands.ProperComparison.Operations.nonempty_bangIsoPush_of_isProper`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ClassicalLanglands.ProperComparison.Operations

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
  {X Y : SmoothVariety k}

/-- A product with a proper smooth scheme, as a smooth variety. -/
def productVariety (X : SmoothVariety k) (a : X.obj.left ⟶ Spec (.of k)) (ha : a = X.obj.hom)
    {Q : Scheme.{u}} (t : Q ⟶ Spec (.of k)) [Smooth t] [IsProper t] : SmoothVariety k :=
  ⟨Over.mk (pullback.fst a t ≫ X.obj.hom), by
    subst ha
    exact ⟨inferInstanceAs (Smooth (pullback.fst X.obj.hom t ≫ X.obj.hom)),
      inferInstanceAs (IsSeparated (pullback.fst X.obj.hom t ≫ X.obj.hom)),
      inferInstanceAs (QuasiCompact (pullback.fst X.obj.hom t ≫ X.obj.hom))⟩⟩

/-- The projection of such a product. -/
def productFst (X : SmoothVariety k) (a : X.obj.left ⟶ Spec (.of k)) (ha : a = X.obj.hom)
    {Q : Scheme.{u}} (t : Q ⟶ Spec (.of k)) [Smooth t] [IsProper t] :
    productVariety X a ha t ⟶ X :=
  ObjectProperty.homMk (Over.homMk (pullback.fst a t))

theorem IsComparable.nonempty_bangIsoPush_productFst (a : X.obj.left ⟶ Spec (.of k))
    (ha : a = X.obj.hom) {Q : Scheme.{u}} {t : Q ⟶ Spec (.of k)} [Smooth t] [IsProper t]
    (ht : O.IsComparable t) :
    Nonempty (O.bang (productFst X a ha t) ≅ O.push (productFst X a ha t)) :=
  ht.2.2 _ (pullback.snd a t) (ha ▸ (IsPullback.of_hasPullback a t).flip)

/-- **The direct image from a Chow reduction is inverted.** -/
theorem isIso_app_push_of_factorisation
    (hline : ∀ Y : SmoothVariety k, Nonempty
      (O.bang (pullbackSnd (toPoint lineVariety) (toPoint Y)) ≅
        O.push (pullbackSnd (toPoint lineVariety) (toPoint Y))))
    (f : X ⟶ Y) (θ : O.bang f ⟶ O.push f)
    (hθ : ∀ (x : point ⟶ X) (N : H point), IsIso (θ.app ((O.push x).obj N)))
    {P S : SmoothVariety k} (π : P ⟶ X) (hπ : Nonempty (O.bang π ≅ O.push π)) (p : S ⟶ Y)
    (hp : Nonempty (O.bang p ≅ O.push p)) (m : P ⟶ S) (hm : m ≫ p = π ≫ f) {Z : Scheme.{u}}
    (i : Z ⟶ P.obj.left) [IsClosedImmersion (i ≫ toSchemeHom m)] {U : P.obj.left.Opens}
    (hU : (U : Set P.obj.left)ᶜ = Set.range i) {N : H P} (hN : O.vanishesOn P U N) :
    IsIso (θ.app ((O.push π).obj N)) := by
  obtain ⟨θm, hθm⟩ := O.exists_comparison m
  let ι' := (O.vanishesOn P U).ι
  have : ∀ A, IsIso ((Functor.whiskerLeft ι' θm).app A) := fun A =>
    O.isIso_app_of_isClosedImmersion_comp hline m i hU θm hθm A.property
  have : IsIso (Functor.whiskerLeft ι' θm) := NatIso.isIso_of_isIso_app _
  let eG : (ι' ⋙ O.push π) ⋙ O.push f ≅ ι' ⋙ O.push (π ≫ f) :=
    Functor.isoWhiskerLeft ι' (O.pushComp π f).some
  let eF : (ι' ⋙ O.push π) ⋙ O.bang f ≅ ι' ⋙ O.push (π ≫ f) :=
    Functor.isoWhiskerLeft ι' (Functor.isoWhiskerRight hπ.some.symm (O.bang f) ≪≫
      (O.bangComp π f).some ≪≫ (O.nonempty_bangComp_eq m p hm).some.symm) ≪≫
    Functor.isoWhiskerRight (asIso (Functor.whiskerLeft ι' θm)) (O.bang p) ≪≫
    Functor.isoWhiskerLeft (ι' ⋙ O.push m) hp.some ≪≫
    Functor.isoWhiskerLeft ι' (O.nonempty_pushComp_eq m p hm).some
  let τ := Functor.whiskerLeft (ι' ⋙ O.push π) θ
  have : IsIso τ := O.isIso_of_points (π ≫ f) eF eG τ fun x hx A =>
    (NatTrans.isIso_app_iff_of_iso θ ((O.pushComp x π).some.app A)).2 (hθ (x ≫ π) A)
  exact inferInstanceAs (IsIso (τ.app ⟨N, hN⟩))

/-- **Proper direct images.** For a proper map the two direct images are isomorphic. -/
theorem nonempty_bangIsoPush_of_isProper
    (hline : ∀ Y : SmoothVariety k, Nonempty
      (O.bang (pullbackSnd (toPoint lineVariety) (toPoint Y)) ≅
        O.push (pullbackSnd (toPoint lineVariety) (toPoint Y))))
    (f : X ⟶ Y) [IsProper (toSchemeHom f)] : Nonempty (O.bang f ≅ O.push f) := by
  obtain ⟨θ, hθ⟩ := O.exists_comparison f
  suffices h : ∀ M, IsIso (θ.app M) by
    have : IsIso θ := NatIso.isIso_of_isIso_app θ
    exact ⟨asIso θ⟩
  intro M
  have := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  have : CompactSpace X.obj.left := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  have : AlgebraicGeometry.IsNoetherian X.obj.left := {}
  refine (NatTrans.isIso_app_iff_of_iso θ ((shiftFunctorZero (H X) ℤ).app M)).1
    (ObjectProperty.prop_of_supportedIn θ.shiftInvertible ⊤
      (fun Z : Closeds X.obj.left => O.vanishesOn X Z.compl)
      (fun A _ hA => O.isZero_of_cover (fun _ : Unit => (⊥ : Closeds X.obj.left).compl)
        (fun p => ⟨(), fun h => h⟩) fun _ => hA)
      ?_ ⊤ M trivial ?_ 0)
  swap
  · exact O.vanishesOn_mono (fun p hp => (hp trivial).elim) (O.vanishesOn_bot M)
  intro Z η hη V₁ hηV₁ hsub A _ hA
  obtain ⟨Q, t, Z', h, V, γ, hC, ht, -, hh, hhm, hfst, hηV, hV₁, hVaff, hγ, hmaps⟩ :=
    exists_chow_section Y.obj.hom (toSchemeHom f) (fun Q t => O.IsComparable t)
      (O.isComparable_projectiveLine hline) (fun Q R q r hq hr => hq.prod O hr) η V₁ hηV₁
  have := hC.1
  let P := productVariety X (toSchemeHom f ≫ Y.obj.hom) (Over.w f.hom) t
  let π : P ⟶ X := productFst X (toSchemeHom f ≫ Y.obj.hom) (Over.w f.hom) t
  let S := productVariety Y Y.obj.hom rfl t
  let p : S ⟶ Y := productFst Y Y.obj.hom rfl t
  let m : P ⟶ S := ObjectProperty.homMk (Over.homMk
    (pullback.map (toSchemeHom f ≫ Y.obj.hom) t Y.obj.hom t (toSchemeHom f) (𝟙 Q) (𝟙 _)
      (by simp) (by simp))
    ((pullback.lift_fst_assoc _ _ _ Y.obj.hom).trans
      ((Category.assoc _ _ _).trans (congrArg (pullback.fst _ t ≫ ·) (Over.w f.hom)))))
  have hm : m ≫ p = π ≫ f :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))
  let j := openInclusion X V
  let γ' : restrictOpen X V ⟶ P := ObjectProperty.homMk (Over.homMk γ
    ((Category.assoc γ (pullback.fst _ t) X.obj.hom).symm.trans
      (congrArg (· ≫ X.obj.hom) hγ)))
  have hγ' : γ' ≫ π = j := ObjectProperty.hom_ext _ (Over.OverMorphism.ext hγ)
  let UP : P.obj.left.Opens := ⟨(Set.range h)ᶜ, h.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let h' : Z' ⟶ P.obj.left := h
  have : IsClosedImmersion (h' ≫ toSchemeHom m) := hhm
  -- the direct image from the section
  have hsupp : ∀ B : H X, O.vanishesOn X Z.compl B →
      IsIso (θ.app ((O.push j).obj ((O.pull j).obj B))) := fun B hB => by
    have hN : O.vanishesOn P UP ((O.push γ').obj ((O.pull j).obj B)) :=
      O.vanishesOn_push γ' (O.vanishesOn_mono (U := toSchemeHom j ⁻¹ᵁ Z.compl) (fun v hv hvZ =>
        (show γ v ∈ (Set.range h)ᶜ from hv) (hmaps (hsub ⟨hvZ, hV₁ (v : V).2⟩)))
        (O.vanishesOn_pull j hB))
    exact (NatTrans.isIso_app_iff_of_iso θ
      ((O.nonempty_pushComp_eq γ' π hγ').some.app ((O.pull j).obj B))).1
        (O.isIso_app_push_of_factorisation hline f θ hθ π
          (hC.nonempty_bangIsoPush_productFst O _ _) p (hC.nonempty_bangIsoPush_productFst O _ _)
          m hm h' (U := UP) (compl_compl _) hN)
  obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle ((O.openAdj j).unit.app A)
  refine ⟨_, inv_rot_of_distTriang _ hT, ⟨Iso.refl A⟩, fun n => ?_, trivial,
    Z ⊓ V.compl, ?_, ?_⟩
  · refine (NatTrans.isIso_app_iff_of_iso θ
      ((((O.push j).commShiftIso n).app _).symm ≪≫
        (O.push j).mapIso (((O.pull j).commShiftIso n).app A).symm)).2
      (hsupp _ (((shiftFunctor _ n).map_isZero hA).of_iso (((O.pull _).commShiftIso n).app A)))
  · exact lt_of_le_of_ne inf_le_left fun e =>
      ((e.symm ▸ hη : η ∈ Z ⊓ V.compl).2) hηV
  · refine O.vanishesOn_of_le_iSup (U := fun b : Bool => cond b Z.compl V)
      (fun q hq => ?_) fun b => ?_
    · by_cases hqV : q ∈ V
      · exact ⟨false, hqV⟩
      · exact ⟨true, fun hqZ => hq ⟨hqZ, hqV⟩⟩
    have hC : O.vanishesOn X (cond b Z.compl V) C := by
      cases b
      · refine Triangle.isZero₃_of_isIso₁ _ ((O.pull _).map_distinguished _ hT) ?_
        have := O.isIso_openAdj_counit j
        have : IsIso ((O.pull j).map ((O.openAdj j).unit.app A) ≫
            (O.openAdj j).counit.app ((O.pull j).obj A)) := by
          rw [(O.openAdj j).left_triangle_components A]; exact IsIso.id _
        exact IsIso.of_isIso_comp_right ((O.pull j).map ((O.openAdj j).unit.app A))
          ((O.openAdj j).counit.app ((O.pull j).obj A))
      · exact Triangle.isZero₃_of_isIso₁ _ ((O.pull _).map_distinguished _ hT)
          ⟨0, hA.eq_of_src _ _, (O.vanishesOn_push j (O.vanishesOn_pull j hA)).eq_of_src _ _⟩
    exact ((shiftFunctor _ (-1 : ℤ)).map_isZero hC).of_iso (((O.pull _).commShiftIso (-1)).app C)

end ClassicalLanglands.ProperComparison.Operations

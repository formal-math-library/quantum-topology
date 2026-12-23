import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DualisingTrace
import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionOfCounit
import Canon.Lemmas.DerivedGeometry.ProperPushforward.UnitClass
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.UnitVertexObject

/-!
# The trace on the diagonal as classes of sheaves

Let `Δ'` be right adjoint to pullback along the diagonal `D` of `X ×_Y X` and let `τ` map `Δ' 1`
to the pullback of `E` along the second projection, with maps `c ⊗ F (Δ' 1) ⟶ F (q^* E)`
corresponding to maps `c ⟶ F (Δ' 1)` after every monoidal functor `F`.  Restricted along `D` this
is a class `a : D^* Q ⟶ w₀` of sheaves on `X`, `Q` and `w₀` sheaves of the classes of `Δ' 1`
and `E`, with the same property after every monoidal functor out of the sheaves on `X`, such as
evaluation at a point; the class corresponding to `a` is the pullback along `D` of the unit
`v : O ⟶ Q` of the adjunction at a unit sheaf `O` (Gaitsgory–Rozenblyum, *A study in derived
algebraic geometry* I.4, 5.1).

## Main results

* `DerivedGeometry.Prestack.exists_trace_classes_of_iso`: the classes;
* `DerivedGeometry.Prestack.exists_trace_classes_structureSheaf`: at the structure sheaves.
-/

universe u w w'

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open Functor.OplaxMonoidal (η)
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

/-- A family of bijections `(c ⊗ V ⟶ W) ≃ (c ⟶ V)`, natural in `c`, moves along isomorphisms of
`V` and of `W`. -/
private theorem exists_natural_equiv_congr {M : Type*} [Category M] [MonoidalCategory M]
    {V V' W W' : M} (α : V' ≅ V) (β : W' ≅ W) (Φ : ∀ c : M, (c ⊗ V ⟶ W) ≃ (c ⟶ V))
    (hΦ : ∀ {c c' : M} (z : c' ⟶ c) (g : c ⊗ V ⟶ W), Φ c' (z ▷ _ ≫ g) = z ≫ Φ c g)
    {t : V ⟶ W} {t' : V' ⟶ W'} (ht : t' ≫ β.hom = α.hom ≫ t) {u : 𝟙_ M ⟶ V} {u' : 𝟙_ M ⟶ V'}
    (hu : u' ≫ α.hom = u) (h : Φ (𝟙_ M) ((λ_ V).hom ≫ t) = u) :
    ∃ Φ' : ∀ c : M, (c ⊗ V' ⟶ W') ≃ (c ⟶ V'),
      (∀ {c c' : M} (z : c' ⟶ c) (g : c ⊗ V' ⟶ W'), Φ' c' (z ▷ _ ≫ g) = z ≫ Φ' c g) ∧
      Φ' (𝟙_ M) ((λ_ V').hom ≫ t') = u' := by
  refine ⟨fun c => ((Iso.homCongr (whiskerLeftIso c α) β).trans (Φ c)).trans
    (Iso.homCongr (Iso.refl c) α.symm), fun {c c'} z g => ?_, ?_⟩
  · simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
      whiskerLeftIso_inv, Iso.symm_hom, Category.assoc]
    rw [whisker_exchange_assoc, hΦ, Category.assoc]
  · simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
      whiskerLeftIso_inv, Iso.symm_hom, Category.assoc, ht]
    rw [leftUnitor_naturality_assoc, α.inv_hom_id_assoc, h, ← hu, Category.assoc, α.hom_inv_id,
      Category.comp_id]

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [SSet.Quasicategory (DGAlgebra k)]
  [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X Y : Prestack k} (f : X ⟶ Y)

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- **The trace on the diagonal at a given sheaf of the class of `Δ' 1`.**  Let `v : O ⟶ Q` be the
unit of the adjunction up to isomorphisms of `O` with the unit and of `Q` with `Δ' 1`.  Then some
`a : D^* Q ⟶ w₀` corresponds to `D^* v` after every monoidal functor. -/
theorem exists_trace_classes_of_iso {Δ'} (adjC : colourPullback hq (selfDiagonal f) ⊣ Δ') {E}
    (τ : Δ'.obj (𝟙_ _) ⟶ (colourPullback hq (fibreProduct.snd f f)).obj E)
    (hτ : ∀ {M : Type w} [Category.{w'} M] [MonoidalCategory M]
      (F : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (fibreProduct f f))) ⥤ M)
      [F.Monoidal],
      ∃ Φ : ∀ c : M, (c ⊗ F.obj (Δ'.obj (𝟙_ _)) ⟶
          F.obj ((colourPullback hq (fibreProduct.snd f f)).obj E)) ≃
        (c ⟶ F.obj (Δ'.obj (𝟙_ _))),
      (∀ {c c' : M} (z : c' ⟶ c) (g : c ⊗ F.obj (Δ'.obj (𝟙_ _)) ⟶
          F.obj ((colourPullback hq (fibreProduct.snd f f)).obj E)),
        Φ c' (z ▷ _ ≫ g) = z ≫ Φ c g) ∧
      Φ (𝟙_ M) ((λ_ _).hom ≫ F.map τ) = Functor.LaxMonoidal.ε F ≫
        F.map (adjC.homEquiv _ _ (η (colourPullback hq (selfDiagonal f)))))
    {O Q : ((SSet.truncation 2).obj (QCoh (fibreProduct f f) : SSet.{u + 1})).HomotopyCategory}
    (oT : (underlyingToColours (qcohMonoidal hq (fibreProduct f f))).obj O ≅ 𝟙_ _)
    (iQ : (underlyingToColours (qcohMonoidal hq (fibreProduct f f))).obj Q ≅ Δ'.obj (𝟙_ _))
    (v : O ⟶ Q) (hv : (underlyingToColours (qcohMonoidal hq (fibreProduct f f))).map v ≫ iQ.hom =
      oT.hom ≫ adjC.homEquiv _ _ (η (colourPullback hq (selfDiagonal f)))) :
    ∃ (w₀ : (QCoh X : SSet.{u + 1}) _⦋0⦌) (_ : colourAt (qcohMonoidal hq X) w₀ ≅ E)
      (a : (HoCat.functor (qcatPullback hq (selfDiagonal f))).obj Q ⟶
        Truncated.HomotopyCategory.mk w₀)
      (oX : (underlyingToColours (qcohMonoidal hq X)).obj
        ((HoCat.functor (qcatPullback hq (selfDiagonal f))).obj O) ≅ 𝟙_ _),
      ∀ {M : Type w} [Category.{w'} M] [MonoidalCategory M]
        (F : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq X)) ⥤ M) [F.Monoidal],
        ∃ Φ : ∀ c : M, (c ⊗ F.obj ((underlyingToColours (qcohMonoidal hq X)).obj
              ((HoCat.functor (qcatPullback hq (selfDiagonal f))).obj Q)) ⟶
            F.obj (colourAt (qcohMonoidal hq X) w₀)) ≃
          (c ⟶ F.obj ((underlyingToColours (qcohMonoidal hq X)).obj
              ((HoCat.functor (qcatPullback hq (selfDiagonal f))).obj Q))),
        (∀ {c c' : M} (z : c' ⟶ c) (g : c ⊗ _ ⟶ _), Φ c' (z ▷ _ ≫ g) = z ≫ Φ c g) ∧
        Φ (𝟙_ M) ((λ_ _).hom ≫ F.map ((underlyingToColours (qcohMonoidal hq X)).map a)) =
          Functor.LaxMonoidal.ε F ≫ F.map (oX.inv ≫ (underlyingToColours (qcohMonoidal hq X)).map
            ((HoCat.functor (qcatPullback hq (selfDiagonal f))).map v)) := by
  let LT := underlyingToColours (qcohMonoidal hq (fibreProduct f f))
  let LX := underlyingToColours (qcohMonoidal hq X)
  have : LT.IsEquivalence := isEquivalence_underlyingToColours _
  have : LX.IsEquivalence := isEquivalence_underlyingToColours _
  let Δ := colourPullback hq (selfDiagonal f)
  let P := HoCat.functor (qcatPullback hq (selfDiagonal f))
  let e : LT ⋙ Δ ≅ P ⋙ LX :=
    underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback hq (selfDiagonal f))
  obtain ⟨w₀, ⟨i₀⟩⟩ : ∃ x : (QCoh X : SSet.{u + 1}) _⦋0⦌,
      Nonempty (LX.obj (Truncated.HomotopyCategory.mk x) ≅ E) := by
    obtain ⟨x, hx⟩ := Truncated.HomotopyCategory.mk_surjective (LX.objPreimage E)
    exact ⟨x, ⟨eqToIso (congrArg LX.obj hx) ≪≫ LX.objObjPreimageIso _⟩⟩
  obtain ⟨θ⟩ := nonempty_colourPullback_section hq
    (fibreProduct.lift_snd (𝟙 X) (𝟙 X) (f := f) (g := f) rfl)
  let jQ : LX.obj (P.obj Q) ≅ Δ.obj (Δ'.obj (𝟙_ _)) := (e.app _).symm ≪≫ Δ.mapIso iQ
  let oX : LX.obj (P.obj O) ≅ 𝟙_ _ :=
    (e.app _).symm ≪≫ Δ.mapIso oT ≪≫ (Functor.Monoidal.εIso Δ).symm
  obtain ⟨a, ha⟩ := LX.map_surjective (jQ.hom ≫ Δ.map τ ≫ θ.hom.app E ≫ i₀.inv)
  refine ⟨w₀, i₀, a, oX, fun {M} _ _ F _ => ?_⟩
  obtain ⟨Φ, hΦ, hΦτ⟩ := hτ (Δ ⋙ F)
  let α := F.mapIso jQ
  let β : F.obj (LX.obj (Truncated.HomotopyCategory.mk w₀)) ≅
      (Δ ⋙ F).obj ((colourPullback hq (fibreProduct.snd f f)).obj E) :=
    F.mapIso (i₀ ≪≫ (θ.app E).symm)
  have hu : oX.inv ≫ LX.map (P.map v) ≫ jQ.hom =
      Functor.LaxMonoidal.ε Δ ≫ Δ.map (adjC.homEquiv _ _ (η Δ)) := by
    have hn := e.hom.naturality v
    simp only [Functor.comp_map] at hn
    simp only [oX, jQ, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
      Functor.mapIso_inv, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv, Category.assoc]
    rw [← reassoc_of% hn, e.hom_inv_id_app_assoc, ← Functor.map_comp, hv]
    simp [← Functor.map_comp, Δ]
  exact exists_natural_equiv_congr (V' := F.obj (LX.obj (P.obj _))) α β Φ hΦ
    (show F.map (LX.map a) ≫ β.hom = α.hom ≫ (Δ ⋙ F).map τ by rw [ha]; simp [α, β])
    (show (Functor.LaxMonoidal.ε F ≫ F.map (oX.inv ≫ LX.map (P.map v))) ≫ α.hom =
        Functor.LaxMonoidal.ε (Δ ⋙ F) ≫ (Δ ⋙ F).map (adjC.homEquiv _ _ (η Δ)) by
      simp only [α, Functor.mapIso_hom, Category.assoc, ← Functor.map_comp, hu]
      simp) hΦτ

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- **The trace on the diagonal at the structure sheaves.**  The pushforward of the structure
sheaf of `X` and the transpose of the identification of the structure sheaves serve as `Q` and
`v`. -/
theorem exists_trace_classes_structureSheaf {Δ'} (adjC : colourPullback hq (selfDiagonal f) ⊣ Δ')
    {E}
    (τ : Δ'.obj (𝟙_ _) ⟶ (colourPullback hq (fibreProduct.snd f f)).obj E)
    (hτ : ∀ {M : Type w} [Category.{w'} M] [MonoidalCategory M]
      (F : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (fibreProduct f f))) ⥤ M)
      [F.Monoidal],
      ∃ Φ : ∀ c : M, (c ⊗ F.obj (Δ'.obj (𝟙_ _)) ⟶
          F.obj ((colourPullback hq (fibreProduct.snd f f)).obj E)) ≃
        (c ⟶ F.obj (Δ'.obj (𝟙_ _))),
      (∀ {c c' : M} (z : c' ⟶ c) (g : c ⊗ F.obj (Δ'.obj (𝟙_ _)) ⟶
          F.obj ((colourPullback hq (fibreProduct.snd f f)).obj E)),
        Φ c' (z ▷ _ ≫ g) = z ≫ Φ c g) ∧
      Φ (𝟙_ M) ((λ_ _).hom ≫ F.map τ) = Functor.LaxMonoidal.ε F ≫
        F.map (adjC.homEquiv _ _ (η (colourPullback hq (selfDiagonal f)))))
    {GD : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh (fibreProduct f f) : SSet.{u + 1})).HomotopyCategory}
    (adjD : mapHomotopyCategory
      ((SSet.truncation 2).map (underlyingPullback (selfDiagonal f))) ⊣ GD)
    (v : Truncated.HomotopyCategory.mk (V := (truncation 2).obj
        (QCoh (fibreProduct f f) : SSet.{u + 1})) (structureSheaf (fibreProduct f f)) ⟶
      GD.obj (Truncated.HomotopyCategory.mk (structureSheaf X)))
    (hv : (mapHomotopyCategory
        ((SSet.truncation 2).map (underlyingPullback (selfDiagonal f)))).map v ≫
      adjD.counit.app (Truncated.HomotopyCategory.mk (structureSheaf X)) =
      eqToHom (mapHomotopyCategory_structureSheaf (selfDiagonal f))) :
    ∃ (w₀ : (QCoh X : SSet.{u + 1}) _⦋0⦌) (_ : colourAt (qcohMonoidal hq X) w₀ ≅ E)
      (a : (HoCat.functor (qcatPullback hq (selfDiagonal f))).obj
          (GD.obj (Truncated.HomotopyCategory.mk (structureSheaf X))) ⟶
        Truncated.HomotopyCategory.mk w₀)
      (oX : (underlyingToColours (qcohMonoidal hq X)).obj
        ((HoCat.functor (qcatPullback hq (selfDiagonal f))).obj
          (Truncated.HomotopyCategory.mk (structureSheaf (fibreProduct f f)))) ≅ 𝟙_ _),
      ∀ {M : Type w} [Category.{w'} M] [MonoidalCategory M]
        (F : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq X)) ⥤ M) [F.Monoidal],
        ∃ Φ : ∀ c : M, (c ⊗ F.obj ((underlyingToColours (qcohMonoidal hq X)).obj
              ((HoCat.functor (qcatPullback hq (selfDiagonal f))).obj
                (GD.obj (Truncated.HomotopyCategory.mk (structureSheaf X))))) ⟶
            F.obj (colourAt (qcohMonoidal hq X) w₀)) ≃
          (c ⟶ F.obj ((underlyingToColours (qcohMonoidal hq X)).obj
              ((HoCat.functor (qcatPullback hq (selfDiagonal f))).obj
                (GD.obj (Truncated.HomotopyCategory.mk (structureSheaf X)))))),
        (∀ {c c' : M} (z : c' ⟶ c) (g : c ⊗ _ ⟶ _), Φ c' (z ▷ _ ≫ g) = z ≫ Φ c g) ∧
        Φ (𝟙_ M) ((λ_ _).hom ≫ F.map ((underlyingToColours (qcohMonoidal hq X)).map a)) =
          Functor.LaxMonoidal.ε F ≫ F.map (oX.inv ≫ (underlyingToColours (qcohMonoidal hq X)).map
            ((HoCat.functor (qcatPullback hq (selfDiagonal f))).map v)) := by
  let O := Truncated.HomotopyCategory.mk
    (V := (truncation 2).obj (QCoh (fibreProduct f f) : SSet.{u + 1}))
    (structureSheaf (fibreProduct f f))
  let LT := underlyingToColours (qcohMonoidal hq (fibreProduct f f))
  let LX := underlyingToColours (qcohMonoidal hq X)
  have : LT.IsEquivalence := isEquivalence_underlyingToColours _
  have : LX.IsEquivalence := isEquivalence_underlyingToColours _
  let Δ := colourPullback hq (selfDiagonal f)
  let e : LT ⋙ Δ ≅ mapHomotopyCategory
      ((SSet.truncation 2).map (underlyingPullback (selfDiagonal f))) ⋙ LX :=
    underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback hq (selfDiagonal f))
  obtain ⟨oT⟩ : Nonempty (LT.obj O ≅ 𝟙_ _) := nonempty_objColour_iso_unit
    ((isUnitVertex_structureSheaf (fibreProduct f f)).isUnitObject
      (qcohMonoidal hq (fibreProduct f f)).isSymmetricMonoidal)
  let eq₀ := eqToIso (mapHomotopyCategory_structureSheaf (selfDiagonal f))
  let oX₀ : LX.obj (Truncated.HomotopyCategory.mk (structureSheaf X)) ≅ 𝟙_ _ :=
    LX.mapIso eq₀.symm ≪≫ (e.app O).symm ≪≫ Δ.mapIso oT ≪≫ (Functor.Monoidal.εIso Δ).symm
  obtain ⟨iQ, hiQ⟩ := exists_iso_of_universal_counit adjC
    ((e.hom.app _ ≫ LX.map (adjD.counit.app _)) ≫ oX₀.hom) fun V => by
      have h := ((Iso.refl _).homCongr oX₀).bijective.comp
        (bijective_transport_counit adjD e (Truncated.HomotopyCategory.mk (structureSheaf X)) V)
      refine (congrArg Function.Bijective (funext fun x => ?_)).mp h
      change (Iso.refl _).homCongr oX₀ (Δ.map x ≫ e.hom.app _ ≫ LX.map (adjD.counit.app _)) = _
      rw [Iso.homCongr_apply, Iso.refl_inv, Category.id_comp]
      exact Category.assoc _ _ _
  refine exists_trace_classes_of_iso hq f adjC τ hτ oT iQ v
    ((adjC.homEquiv _ _).symm.injective ?_)
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm,
    Equiv.symm_apply_apply, Adjunction.homEquiv_counit, hiQ]
  show Δ.map (LT.map v) ≫ (e.hom.app _ ≫ LX.map (adjD.counit.app _)) ≫ oX₀.hom =
    Δ.map oT.hom ≫ η Δ
  have hn := e.hom.naturality_assoc v (LX.map (adjD.counit.app _) ≫ oX₀.hom)
  simp only [Functor.comp_map] at hn
  rw [Category.assoc, hn, ← Functor.map_comp_assoc, hv]
  simp [oX₀, eq₀, Δ, eqToHom_map]
  exact e.hom_inv_id_app_assoc O _

end DerivedGeometry.Prestack

end

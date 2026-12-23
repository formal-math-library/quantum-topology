/-
Cells of the circle on two pairs of pants and discs are conjugate.
-/
import Canon.Lemmas.BordismPresentation.Model.AssociatorUnique
import Canon.Lemmas.BordismPresentation.Model.CircleReflection
import Canon.Lemmas.BordismPresentation.Model.Triangle
import Canon.Lemmas.BordismPresentation.Signature.Forget.CircleTransfer

/-!
# Cells of the circle are unique up to change of models

For given models the five cells of the circle are unique: an associator class is the class of
regrouping, a unitor class is the only one which keeps the real points, and the classes of the
braiding and of the twist are unique.  Standard models of two pairs of pants, or of two discs, give
an isomorphism of these surfaces, and conjugation by it carries cells of the circle to cells of
the circle.  So two inputs of the circle differ by this conjugation.

## Main results

* `BordismPresentation.Model.eq_of_keeps_companion`: rigidity of the cylinder over the circle.
* `BordismPresentation.Model.BuildInput.IsCircleInput.exists_conj`: the conjugation.
-/

open scoped Manifold ContDiff CategoryTheory.Prod ComplexConjugate
open CategoryTheory Bicategory Set
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.Model

/-- Only one class into a cylinder over the circle keeps the real points. -/
theorem eq_of_keeps_companion {X : CobBicat 1} (φ : Tight X (CobBicat.of circle))
    {RX : Set X.as.carrier} (hφ : ∀ x, φ.1 x ∈ circleReal ↔ x ∈ RX) {S : X ⟶ CobBicat.of circle}
    {R : Set (BordismB.carrier S)} {a b : S ⟶ companion φ}
    (ha : Keeps R (companionSet φ RX) a) (hb : Keeps R (companionSet φ RX) b) : a = b := by
  obtain ⟨κ, hκ, hκc, -⟩ :=
    exists_conjModel_ring (ρ₀ := 1 / 12) (by norm_num) (by norm_num)
  have hid : IsRealSet circleReal circleReal (𝟙 (CobBicat.of circle))
      (segmentSet circleReal) := isRealSet_segmentSet circleReal
  have key : ∀ w : Circle, (w : ℂ).im = 0 ↔ w⁻¹ = w := fun w => by
    rw [← Circle.coe_inj, Circle.coe_inv_eq_conj, Complex.conj_eq_iff_im]
  have hreal : ∀ c : (BordismB.cylinder circle).carrier,
      c ∈ segmentSet (M := circle) circleReal ↔ (κ c).im = 0 := fun c => by
    obtain ⟨⟨v, x⟩, rfl⟩ := (cylinderDiffeomorph circle).symm.surjective c
    refine Iff.trans ?_ ((fixed_reflection hκ.isPlanarEmbedding.1 hκc _))
    let Φ := cylinderDiffeomorph circle
    change (Φ (Φ.symm (v, x))).2 ∈ circleReal ↔
      Φ.symm ((Φ (Φ.symm (v, x))).1, circleConj (Φ (Φ.symm (v, x))).2) = Φ.symm (v, x)
    rw [Φ.apply_symm_apply]
    refine Iff.trans ?_ Φ.symm.injective.eq_iff.symm
    exact (key x).trans ⟨fun h => congrArg (Prod.mk v) h, fun h => congrArg Prod.snd h⟩
  have hr : Keeps (companionSet φ RX) (glueSet (companionSet φ RX) (segmentSet circleReal))
      (ρ_ (companion φ)).inv :=
    keeps_inv (ρ_ (companion φ))
      (keeps_ofDiffeo _ (rightUnitDiffeo_mem_iff (isRealSet_companion φ hφ)))
  refine (keeps_comp hr (keeps_inUnit φ hφ hid)).eq_of_rigid (fun p hp => ?_) ha hb
  exact ofDiffeo_eq_id_of_real (isAxialModel_readIn hκ φ) p fun x hx =>
    (hreal (p x)).1 ((hp x).2 ((hreal x).2 hx))

section Unique

variable {μ : (CobBicat.of circle).sum (CobBicat.of circle) ⟶ CobBicat.of circle}
  {u : emptyObj 1 ⟶ CobBicat.of circle} {ι : BordismB.carrier μ → ℂ}
  {κ : BordismB.carrier u → ℂ} {σ : BordismB.carrier μ → BordismB.carrier μ}
  {δ : BordismB.carrier u → BordismB.carrier u}

/-- A left unitor class is unique. -/
theorem leftUnitorClass_unique (hι : IsStandardPants μ ι) (hκ : IsStandardDisc u κ)
    (hσ : ∀ p, ι (σ p) = conj (ι p)) (hδ : ∀ p, κ (δ p) = conj (κ p))
    {a b : homSum u (𝟙 (CobBicat.of circle)) ≫ μ ⟶
      companion (Tight.emptySum (CobBicat.of circle))}
    (ha : Class.IsUnitorClass (W := μ) (D := u) (C := 𝟙 (CobBicat.of circle))
      (L := companion (Tight.emptySum (CobBicat.of circle))) a σ δ
      (glueL (homSum u (𝟙 (CobBicat.of circle))) μ) (glueR (homSum u (𝟙 (CobBicat.of circle))) μ)
      Sum.inl Sum.inr)
    (hb : Class.IsUnitorClass (W := μ) (D := u) (C := 𝟙 (CobBicat.of circle))
      (L := companion (Tight.emptySum (CobBicat.of circle))) b σ δ
      (glueL (homSum u (𝟙 (CobBicat.of circle))) μ) (glueR (homSum u (𝟙 (CobBicat.of circle))) μ)
      Sum.inl Sum.inr) : a = b := by
  obtain ⟨τa, τa', hτa, hXa, hLa⟩ := ha
  obtain ⟨τb, τb', hτb, hXb, hLb⟩ := hb
  have hμ := isRealSet_pants hι
  have hu := isRealSet_disc hκ
  have hid : IsRealSet circleReal circleReal (BordismB.cylinder circle) (segmentSet circleReal) :=
    isRealSet_segmentSet circleReal
  have fσ := fixed_reflection hι.1.1 hσ
  have fδ := fixed_reflection hκ.1.1 hδ
  exact eq_of_keeps_companion _ (emptySum_mem circleReal)
    (keeps_of_isEquivariant_companion hτa ((hu.sum hid).glue hμ) (emptySum_mem circleReal)
      (fixed_sum_cylinder_glue hu hμ fδ fσ hXa) hLa)
    (keeps_of_isEquivariant_companion hτb ((hu.sum hid).glue hμ) (emptySum_mem circleReal)
      (fixed_sum_cylinder_glue hu hμ fδ fσ hXb) hLb)

/-- A right unitor class is unique. -/
theorem rightUnitorClass_unique (hι : IsStandardPants μ ι) (hκ : IsStandardDisc u κ)
    (hσ : ∀ p, ι (σ p) = conj (ι p)) (hδ : ∀ p, κ (δ p) = conj (κ p))
    {a b : homSum (𝟙 (CobBicat.of circle)) u ≫ μ ⟶
      companion (Tight.sumEmpty (CobBicat.of circle))}
    (ha : Class.IsUnitorClass (W := μ) (D := u) (C := 𝟙 (CobBicat.of circle))
      (L := companion (Tight.sumEmpty (CobBicat.of circle))) a σ δ
      (glueL (homSum (𝟙 (CobBicat.of circle)) u) μ) (glueR (homSum (𝟙 (CobBicat.of circle)) u) μ)
      Sum.inr Sum.inl)
    (hb : Class.IsUnitorClass (W := μ) (D := u) (C := 𝟙 (CobBicat.of circle))
      (L := companion (Tight.sumEmpty (CobBicat.of circle))) b σ δ
      (glueL (homSum (𝟙 (CobBicat.of circle)) u) μ) (glueR (homSum (𝟙 (CobBicat.of circle)) u) μ)
      Sum.inr Sum.inl) : a = b := by
  have hμ := isRealSet_pants hι
  have hu := isRealSet_disc hκ
  have hid : IsRealSet circleReal circleReal (BordismB.cylinder circle) (segmentSet circleReal) :=
    isRealSet_segmentSet circleReal
  have fσ := fixed_reflection hι.1.1 hσ
  have fδ := fixed_reflection hκ.1.1 hδ
  have key : ∀ {c}, Class.IsUnitorClass (W := μ) (D := u) (C := 𝟙 (CobBicat.of circle))
      (L := companion (Tight.sumEmpty (CobBicat.of circle))) c σ δ
      (glueL (homSum (𝟙 (CobBicat.of circle)) u) μ) (glueR (homSum (𝟙 (CobBicat.of circle)) u) μ)
      Sum.inr Sum.inl →
      Keeps (glueSet (sumSet (segmentSet circleReal) {p | (κ p).im = 0}) {p | (ι p).im = 0})
        (companionSet (Tight.sumEmpty (CobBicat.of circle)) (endSum circleReal ∅)) c := by
    rintro c ⟨τ, τ', hτ, ⟨τ₁, τ₂, ⟨τd, τc, e₁, e₂, f₁, f₂⟩, g₂, g₁', g₂'⟩, hL⟩
    exact keeps_of_isEquivariant_companion hτ ((hid.sum hu).glue hμ) (sumEmpty_mem circleReal)
      (fixed_cylinder_sum_glue hu hμ fδ fσ
        ⟨τ₁, τ₂, ⟨τc, τd, e₂, e₁, f₂, f₁⟩, g₂, g₁', g₂'⟩) hL
  exact eq_of_keeps_companion _ (sumEmpty_mem circleReal) (key ha) (key hb)

end Unique

/-- Standard models of two pairs of pants give an isomorphism exact on the collars. -/
theorem exists_pantsDiffeo {W W' : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}
    {ι' : W'.carrier → ℂ} (h : IsStandardPants W ι) (h' : IsStandardPants W' ι') :
    ∃ φ : CollarDiffeo W W', (∀ p, ι' (φ p) = ι p) ∧
      ∀ q, φ (W.inCollar q) = W'.inCollar q := by
  obtain ⟨ψ, hψ, hψι⟩ := h.1.exists_diffeomorph h'.1 (h.2.1.trans h'.2.1.symm)
  have hin : ∀ q, ψ (W.inCollar q) = W'.inCollar q := by
    rintro ⟨t, x | x⟩
    · exact h'.1.1 ((hψι _).trans ((h.2.2.1 (t, x)).trans (h'.2.2.1 (t, x)).symm))
    · exact h'.1.1 ((hψι _).trans ((h.2.2.2.1 (t, x)).trans (h'.2.2.2.1 (t, x)).symm))
  exact ⟨⟨ψ, hψ, ⟨1, one_pos, fun q _ => hin q⟩, ⟨1, one_pos, fun q _ =>
    h'.1.1 ((hψι _).trans ((h.2.2.2.2 q).trans (h'.2.2.2.2 q).symm))⟩⟩, hψι, hin⟩

/-- Standard models of two discs give an isomorphism of the discs. -/
theorem exists_discDiffeo {W W' : BordismB (ClosedOrientedManifold.empty 1) circle}
    {κ : W.carrier → ℂ} {κ' : W'.carrier → ℂ} (h : IsStandardDisc W κ)
    (h' : IsStandardDisc W' κ') : ∃ χ : CollarDiffeo W W', ∀ p, κ' (χ p) = κ p := by
  obtain ⟨ψ, hψ, hψκ⟩ := h.1.exists_diffeomorph h'.1 (h.2.1.trans h'.2.1.symm)
  exact ⟨⟨ψ, hψ, ⟨1, one_pos, fun q _ => isEmptyElim q.2⟩, ⟨1, one_pos, fun q _ =>
    h'.1.1 ((hψκ _).trans ((h.2.2 q).trans (h'.2.2 q).symm))⟩⟩, hψκ⟩

/-- The bijection of an isomorphism of bordisms. -/
private def diffeoEquiv {U V : ClosedOrientedManifold 1} {f g : BordismB U V}
    (φ : CollarDiffeo f g) : f.carrier ≃ g.carrier :=
  φ.toDiffeomorph.toEquiv

namespace BuildInput.IsCircleInput

variable {I I' : BuildInput}

/-- **Two inputs of the circle are conjugate** by an isomorphism of the pairs of pants and one of
the discs. -/
theorem exists_conj (hI : I.IsCircleInput) (hI' : I'.IsCircleInput) :
    let T := (BordismBicat 1).monoidal
    ∃ (e : I.mul ≅ I'.mul) (d : I.unit ≅ I'.unit),
      (whiskerRightIso (T.tensorHomIso e (Iso.refl (𝟙 circleObj))) I.mul ≪≫
            whiskerLeftIso (T.tensorHom I'.mul (𝟙 circleObj)) e).hom ≫ I'.assoc.hom =
          I.assoc.hom ≫ T.assocApp circleObj circleObj circleObj ◁
            (whiskerRightIso (T.tensorHomIso (Iso.refl (𝟙 circleObj)) e) I.mul ≪≫
              whiskerLeftIso (T.tensorHom (𝟙 circleObj) I'.mul) e).hom ∧
      (whiskerRightIso (T.tensorHomIso d (Iso.refl (𝟙 circleObj))) I.mul ≪≫
            whiskerLeftIso (T.tensorHom I'.unit (𝟙 circleObj)) e).hom ≫ I'.leftUnit.hom =
          I.leftUnit.hom ∧
      (whiskerRightIso (T.tensorHomIso (Iso.refl (𝟙 circleObj)) d) I.mul ≪≫
            whiskerLeftIso (T.tensorHom (𝟙 circleObj) I'.unit) e).hom ≫ I'.rightUnit.hom =
          I.rightUnit.hom ∧
      e.hom ≫ I'.braid.hom =
          I.braid.hom ≫ (BordismBicat 1).symmetric.braiding.bApp circleObj circleObj ◁ e.hom ∧
      I.twist.hom = I'.twist.hom := by
  intro T
  let K := BordismBicat.monoidalCells 1
  obtain ⟨ι, κ, ⟨-, -, W, ι₀, hW, hWW, hιι⟩, ⟨-, -, D, κ₀, hD, hDD, hκκ⟩, σ, δ, hσ, hδ, hα, hl,
    hr, ⟨f, c, ψ, hfc, hψ, hleg⟩, hθ⟩ := hI.circleCells
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  obtain rfl := eq_of_heq hDD
  obtain rfl := eq_of_heq hκκ
  obtain ⟨ι', κ', ⟨-, -, W', ι₁, hW', hWW', hιι'⟩, ⟨-, -, D', κ₁, hD', hDD', hκκ'⟩, σ', δ', hσ',
    hδ', hα', hl', hr', hβ', hθ'⟩ := hI'.circleCells
  obtain rfl := eq_of_heq hWW'
  obtain rfl := eq_of_heq hιι'
  obtain rfl := eq_of_heq hDD'
  obtain rfl := eq_of_heq hκκ'
  obtain ⟨φ, hφ, hφc⟩ := exists_pantsDiffeo (W := I.mul) (W' := I'.mul) hW hW'
  obtain ⟨χ, hχ⟩ := exists_discDiffeo (W := I.unit) (W' := I'.unit) hD hD'
  let e : I.mul ≅ I'.mul := mapCyl φ
  let d : I.unit ≅ I'.unit := mapCyl χ
  have hσσ : ∀ p, diffeoEquiv φ (σ p) = σ' (diffeoEquiv φ p) := fun p => hW'.1.1 (by
    change ι' (φ.toDiffeomorph (σ p)) = ι' (σ' (φ.toDiffeomorph p))
    rw [hφ, hσ, hσ', hφ])
  have hδδ : ∀ p, diffeoEquiv χ (δ p) = δ' (diffeoEquiv χ p) := fun p => hD'.1.1 (by
    change κ' (χ.toDiffeomorph (δ p)) = κ' (δ' (χ.toDiffeomorph p))
    rw [hχ, hδ, hδ', hχ])
  have he : e.hom = Class.ofDiffeo φ := rfl
  have hd : d.hom = Class.ofDiffeo χ := rfl
  have id_eq := K.hom₂_id_eq (𝟙 circleObj)
  refine ⟨e, d, ?_, ?_, ?_, ?_, hθ.unique hθ'⟩
  · -- the associator
    obtain ⟨P, hP₁, hP₂, hP⟩ := K.exists_hom₂_tensor he id_eq
    obtain ⟨Q, hQ₁, hQ₂, hQ⟩ := K.exists_hom₂_hcomp hP he
    obtain ⟨P', hP'₁, hP'₂, hP'⟩ := K.exists_hom₂_tensor id_eq he
    obtain ⟨Q', hQ'₁, hQ'₂, hQ'⟩ := K.exists_hom₂_hcomp hP' he
    obtain ⟨R, hR₁, hR₂, hR⟩ := K.exists_hom₂_whiskerLeft (T.assocApp circleObj circleObj circleObj)
      hQ'
    have h := hα.transfer Q R (diffeoEquiv φ) (Equiv.refl _) (diffeoEquiv P) (diffeoEquiv P')
      (Equiv.refl _) (diffeoEquiv Q') hσσ (fun _ ht => ht) (fun _ ht => ht) hQ₁ hQ₂ hP₁ hP₂
      hR₁ hR₂ hQ'₁ hQ'₂ hP'₁ hP'₂
    obtain ⟨ιC, ιL, ιR, hM⟩ := exists_treeModels hW'
    obtain ⟨P₀, F, -, hFc, hP₀⟩ := exists_regroupDiffeo hM
    have heq := (assocClass_eq_regroup hW' hσ' hM hFc hP₀ hα').trans
      (assocClass_eq_regroup hW' hσ' hM hFc hP₀ h).symm
    refine (Iso.eq_inv_comp _).1 (heq.trans ?_)
    exact congrArg₂ (fun x y => Class.vcomp x (Class.vcomp I.assoc.hom y))
      (Oriented.CobBicat.inv_eq_ofDiffeo _ Q hQ).symm hR.symm
  · -- the left unitor
    obtain ⟨P, hP₁, hP₂, hP⟩ := K.exists_hom₂_tensor hd id_eq
    obtain ⟨Q, hQ₁, hQ₂, hQ⟩ := K.exists_hom₂_hcomp hP he
    have h := hl.transfer Q (CollarDiffeo.refl _) (diffeoEquiv φ) (diffeoEquiv χ) (Equiv.refl _)
      (diffeoEquiv P) hσσ hδδ (fun _ ht => ht) (fun _ ht => ht) hQ₁ hQ₂ hP₁ hP₂
    erw [Class.ofDiffeo_refl, Class.vcomp_id] at h
    refine (Iso.eq_inv_comp _).1 ((leftUnitorClass_unique hW' hD' hσ' hδ' hl' h).trans ?_)
    exact congrArg (fun x => Class.vcomp x I.leftUnit.hom)
      (Oriented.CobBicat.inv_eq_ofDiffeo _ Q hQ).symm
  · -- the right unitor
    obtain ⟨P, hP₁, hP₂, hP⟩ := K.exists_hom₂_tensor id_eq hd
    obtain ⟨Q, hQ₁, hQ₂, hQ⟩ := K.exists_hom₂_hcomp hP he
    have h := hr.transfer Q (CollarDiffeo.refl _) (diffeoEquiv φ) (diffeoEquiv χ) (Equiv.refl _)
      (diffeoEquiv P) hσσ hδδ (fun _ ht => ht) (fun _ ht => ht) hQ₁ hQ₂ hP₂ hP₁
    erw [Class.ofDiffeo_refl, Class.vcomp_id] at h
    refine (Iso.eq_inv_comp _).1 ((rightUnitorClass_unique hW' hD' hσ' hδ' hr' h).trans ?_)
    exact congrArg (fun x => Class.vcomp x I.rightUnit.hom)
      (Oriented.CobBicat.inv_eq_ofDiffeo _ Q hQ).symm
  · -- the braiding
    obtain ⟨R, hR₁, hR₂, hR⟩ := K.exists_hom₂_whiskerLeft
      ((BordismBicat 1).symmetric.braiding.bApp circleObj circleObj) he
    obtain ⟨B, hB, hBe⟩ := hψ.exists_eq_ofDiffeo
    have hb : K.IsCircleBraiding (A := circleObj) I'.mul ι'
        (e.inv ≫ I.braid.hom ≫
          (BordismBicat 1).symmetric.braiding.bApp circleObj circleObj ◁ e.hom) := by
      refine ⟨f, c, R.toDiffeomorph ∘ ψ ∘ φ.symm.toDiffeomorph, hfc, ?_,
        hleg.transfer (diffeoEquiv φ) (diffeoEquiv R) hφ hφc (fun q => hR₁ (c q)) hR₂⟩
      beta_reduce at hBe ⊢
      erw [K.hom₂_comp₃ (Oriented.CobBicat.inv_eq_ofDiffeo e φ rfl) hR]
      erw [hBe, Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo]
      rw [show R.toDiffeomorph ∘ ψ ∘ φ.symm.toDiffeomorph =
          (φ.symm.trans (B.trans R) : CollarDiffeo _ _).toDiffeomorph from
        funext fun p => congrArg R.toDiffeomorph (hB _).symm]
      exact Class.isMappingCylinder_ofDiffeo _
    exact (Iso.eq_inv_comp _).1 (isCircleBraiding_unique hW' hβ' hb)

end BuildInput.IsCircleInput

end BordismPresentation.Model

end

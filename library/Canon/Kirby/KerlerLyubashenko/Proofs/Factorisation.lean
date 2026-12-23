/-
Functors with an anomaly factor through cobordisms with signatures.
-/
import Canon.Lemmas.Kirby.SignatureBoundary
import Canon.Lemmas.Kirby.TradeCalculus
import Canon.Lemmas.StatementNotions.RelativeCobordism.Proofs.Functor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Factorisation through cobordisms with signatures

A morphism of `3Cob^σ` is a front boundary with a signature.  Every integer lies over each
cobordism, since a separate framed unknot shifts the signature and keeps the front boundary.  A
functor on 2-handlebodies that changes by powers of one scalar `δ` along equal front boundaries, the
exponent being the shift of the signature, factors through cobordisms with signatures and, up to
powers of `δ`, through cobordisms.

## Main results

* `Kirby.tradeRel_iff_boundarySignatureRel`: trades mean equal front boundaries and signatures.
* `Kirby.exists_boundary_eq_and_signature_eq`: every signature over every cobordism.
* `Kirby.map_eq_of_signatureAnomaly`: the functor sees front boundary and signature only.
* `Kirby.exists_factorisation_of_signatureAnomaly`: the factorisations.
-/

universe w v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace Kirby

open HandlebodyCat KirbyDiagram KirbyTangleCat

/-- Kirby calculus: trades relate two 2-handlebodies exactly when these have the same front
boundary and the same signature. -/
theorem tradeRel_iff_boundarySignatureRel {X Y : HandlebodyCat} (W W' : X ⟶ Y) :
    tradeRel W W' ↔ boundarySignatureRel W W' :=
  (tradeRel_iff W W').trans (and_congr_left' (boundaryFunctor_map_eq_iff W W').symm)

/-- A morphism of `3Cob^σ` is a front boundary with a signature. -/
theorem signedBoundaryFunctor_map_eq_iff_boundarySignatureRel {X Y : HandlebodyCat}
    (W W' : X ⟶ Y) :
    signedBoundaryFunctor.map W = signedBoundaryFunctor.map W' ↔ boundarySignatureRel W W' :=
  (signedBoundaryFunctor_map_eq_iff W W').trans
    (and_congr_left' (boundaryFunctor_map_eq_iff W W').symm)

/-- A functor on 2-handlebodies that sees front boundaries only factors through cobordisms. -/
theorem exists_boundaryFunctor_comp_eq {D : Type*} [Category* D] (G : HandlebodyCat ⥤ D)
    (hG : ∀ {X Y : HandlebodyCat} {W W' : X ⟶ Y}, boundaryFunctor.map W = boundaryFunctor.map W' →
      G.map W = G.map W') :
    ∃ F : CobordismCat ⥤ D, boundaryFunctor.toFunctor ⋙ F = G := by
  choose B hB using fun {m n : ℕ} => boundaryFunctor.map_surjective (X := ⟨m⟩) (Y := ⟨n⟩)
  refine ⟨{ obj n := G.obj ⟨n⟩, map x := G.map (B x), map_id n := ?_, map_comp x y := ?_ },
    CategoryTheory.Functor.ext (fun _ => rfl) fun X Y W => ?_⟩
  · rw [← G.map_id]
    exact hG ((hB _).trans (boundaryFunctor.map_id _).symm)
  · rw [← G.map_comp]
    exact hG ((hB _).trans ((boundaryFunctor.map_comp _ _).trans
      (congrArg₂ CategoryStruct.comp (hB x) (hB y))).symm)
  · exact (hG (hB _)).trans ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

/-- A morphism with a separate unknot of framing `1` or `-1` beside it has the same front boundary,
and its signature is shifted by the framing. -/
theorem exists_shift_signature {X Y : HandlebodyCat} (W : X ⟶ Y) (p : Bool) :
    ∃ W' : X ⟶ Y, boundaryFunctor.map W' = boundaryFunctor.map W ∧
      signature W' = signature W + if p then 1 else -1 := by
  obtain ⟨D, hD⟩ := homMk_surjective (tangle W)
  let U : (HandlebodyCat.mk 0) ⟶ ⟨0⟩ := ofDiagram (g := 0) (h := 0) (framedUnknot p)
  have hU : tangle U = homMk (framedUnknot p) := (Category.id_comp _).trans (Category.comp_id _)
  have hfill : ∀ (V : (HandlebodyCat.mk 0) ⟶ ⟨0⟩) (E : KirbyDiagram 0 0), tangle V = homMk E →
      tangle (tensorMor W V) = homMk (D.tensor E) := by
    intro V E hV
    change pairsTensor (tangle W) (tangle V) = _
    rw [← hD, hV, pairsTensor, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  have hW : tensorMor W (𝟙 (HandlebodyCat.mk 0)) = W :=
    HandlebodyCat.hom_ext (pairsTensor_idClass_zero (tangle W))
  refine ⟨tensorMor W U, boundaryFunctor_map_eq_of_boundaryRel ?_, ?_⟩
  · have h : boundaryRel (tensorMor W U) (tensorMor W (𝟙 (HandlebodyCat.mk 0))) := by
      change FrontBoundaryRel (tangle (tensorMor W U)) (tangle (tensorMor W (𝟙 _)))
      rw [hfill U _ hU, hfill (𝟙 _) (KirbyDiagram.id 0) rfl]
      exact .tensor_congr (.deformation (.refl D)) (.blowUp p)
    rwa [hW] at h
  · have h := signature_fill_framedUnknot (Context.tensorLeft D Context.hole) p
    simp only [Context.fill] at h
    refine (signature_ofTangle (W := tensorMor W U) (hfill U _ hU)).trans (h.trans ?_)
    congr 1
    refine (signature_ofTangle (W := W) ?_).symm
    rw [← hfill (𝟙 _) (KirbyDiagram.id 0) rfl, hW]

/-- Over every morphism every integer is the signature of a morphism with the same front
boundary. -/
theorem exists_boundary_eq_and_signature_eq {X Y : HandlebodyCat} (W : X ⟶ Y) (n : ℤ) :
    ∃ W' : X ⟶ Y, boundaryFunctor.map W' = boundaryFunctor.map W ∧ signature W' = n := by
  induction n using Int.inductionOn' (b := signature W) with
  | zero => exact ⟨W, rfl, rfl⟩
  | succ m _ ih =>
    obtain ⟨V, hV, hs⟩ := ih
    obtain ⟨V', hV', hs'⟩ := exists_shift_signature V true
    exact ⟨V', hV'.trans hV, by rw [hs', hs, if_pos rfl]⟩
  | pred m _ ih =>
    obtain ⟨V, hV, hs⟩ := ih
    obtain ⟨V', hV', hs'⟩ := exists_shift_signature V false
    exact ⟨V', hV'.trans hV, by rw [hs', hs, if_neg Bool.false_ne_true, sub_eq_add_neg]⟩

/-- The clauses on cobordisms with signatures: their morphisms are front boundaries with
signatures, the functor to them is full and braided, and forgetting the signature is full with
every integer in each fibre. -/
theorem signedCobordism_fibres :
    (∀ {X Y : HandlebodyCat} (W W' : X ⟶ Y),
      signedBoundaryFunctor.map W = signedBoundaryFunctor.map W' ↔
        boundaryFunctor.map W = boundaryFunctor.map W' ∧
          HandlebodyCat.signature W = HandlebodyCat.signature W') ∧
    (signedBoundaryFunctor.Full ∧ Nonempty signedBoundaryFunctor.Braided) ∧
    (forgetSignature.Full ∧ signedBoundaryFunctor ⋙ forgetSignature = boundaryFunctor.toFunctor ∧
      ∀ {X Y : HandlebodyCat} (M : boundaryFunctor.obj X ⟶ boundaryFunctor.obj Y) (n : ℤ),
        ∃ W : X ⟶ Y, boundaryFunctor.map W = M ∧ HandlebodyCat.signature W = n) := by
  refine ⟨fun W W' => signedBoundaryFunctor_map_eq_iff_boundarySignatureRel W W',
    ⟨inferInstance, ⟨inferInstance⟩⟩, ⟨⟨fun {X Y} f => ?_⟩,
    CategoryTheory.Quotient.lift_spec _ _ _, fun {X Y} M n => ?_⟩⟩
  · obtain ⟨W, hW⟩ := boundaryFunctor.map_surjective (X := X.as) (Y := Y.as) f
    exact ⟨signedBoundaryFunctor.map W, hW⟩
  · obtain ⟨W, rfl⟩ := boundaryFunctor.map_surjective M
    exact exists_boundary_eq_and_signature_eq W n

section Anomaly

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {J : HandlebodyCat ⥤ C} {δ : k}

/-- A functor with an anomaly takes equal values on morphisms with the same front boundary and the
same signature. -/
theorem map_eq_of_signatureAnomaly
    (key : ∀ {X Y : HandlebodyCat} (W W' : X ⟶ Y),
      boundaryFunctor.map W = boundaryFunctor.map W' →
        J.map W = δ ^ (signature W - signature W') • J.map W')
    {X Y : HandlebodyCat} {W W' : X ⟶ Y} (hb : boundaryFunctor.map W = boundaryFunctor.map W')
    (hs : signature W = signature W') : J.map W = J.map W' := by
  rw [key W W' hb, hs, sub_self, zpow_zero, one_smul]

variable [MonoidalCategory C] [BraidedCategory C] [J.Braided]

/-- **Factorisation of a functor with an anomaly**: through cobordisms with signatures by a unique
functor, braided monoidal compatibly, whose values are multiplied by the scalar when the signature
rises by one, and through cobordisms up to powers of the scalar. -/
theorem exists_factorisation_of_signatureAnomaly
    (key : ∀ {X Y : HandlebodyCat} (W W' : X ⟶ Y),
      boundaryFunctor.map W = boundaryFunctor.map W' →
        J.map W = δ ^ (signature W - signature W') • J.map W')
    (hδ : δ ≠ 0) :
    ∃ (J₃ : SignedCobordismCat ⥤ C) (_ : J₃.Braided)
      (h : signedBoundaryFunctor ⋙ J₃ = J),
      NatTrans.IsMonoidal (eqToHom h) ∧
      (∀ G : SignedCobordismCat ⥤ C, signedBoundaryFunctor ⋙ G = J → G = J₃) ∧
      ∃ δ : k, δ ≠ 0 ∧
        (∀ {X Y : HandlebodyCat} (W W' : X ⟶ Y),
          boundaryFunctor.map W = boundaryFunctor.map W' →
            HandlebodyCat.signature W' = HandlebodyCat.signature W + 1 →
              J₃.map (signedBoundaryFunctor.map W') =
                δ • J₃.map (signedBoundaryFunctor.map W)) ∧
        ∃ F : CobordismCat ⥤ CategoryTheory.Quotient (scalarPowerRel (C := C) δ),
          boundaryFunctor.toFunctor ⋙ F =
            J ⋙ CategoryTheory.Quotient.functor (scalarPowerRel (C := C) δ) := by
  let J₃ : SignedCobordismCat ⥤ C := CategoryTheory.Quotient.lift tradeRel J
    fun _ _ W W' h => map_eq_of_signatureAnomaly key ((tradeRel_iff_boundarySignatureRel W W').1 h).1
      ((tradeRel_iff_boundarySignatureRel W W').1 h).2
  let data : J₃.CoreMonoidal :=
    { εIso := Functor.Monoidal.εIso J
      μIso := fun X Y => Functor.Monoidal.μIso J X.as Y.as
      μIso_hom_natural_left := fun {X Y} f Z => by
        obtain ⟨W, rfl⟩ := signedBoundaryFunctor.map_surjective (X := X.as) (Y := Y.as) f
        exact μ_natural_left J W Z.as
      μIso_hom_natural_right := fun {X Y} Z f => by
        obtain ⟨W, rfl⟩ := signedBoundaryFunctor.map_surjective (X := X.as) (Y := Y.as) f
        exact μ_natural_right J Z.as W
      associativity := fun X Y Z => Functor.LaxMonoidal.associativity J X.as Y.as Z.as
      left_unitality := fun X => Functor.LaxMonoidal.left_unitality J X.as
      right_unitality := fun X => Functor.LaxMonoidal.right_unitality J X.as }
  let _ : J₃.Monoidal := data.toMonoidal
  let hB : J₃.Braided :=
    { braided := fun X Y => Functor.LaxBraided.braided (F := J) X.as Y.as }
  have hspec : signedBoundaryFunctor ⋙ J₃ = J := CategoryTheory.Quotient.lift_spec _ _ _
  refine ⟨J₃, hB, hspec, ⟨?_, fun X Y => ?_⟩,
    fun G hG => CategoryTheory.Quotient.lift_unique _ _ _ G hG, δ, hδ, fun W W' hb hs => ?_,
    exists_boundaryFunctor_comp_eq (J ⋙ CategoryTheory.Quotient.functor _)
      fun {X Y W W'} h => ?_⟩
  · rw [eqToHom_app, Functor.LaxMonoidal.comp_ε]
    show (ε J ≫ J.map (𝟙 _)) ≫ 𝟙 _ = ε J
    rw [J.map_id, Category.comp_id, Category.comp_id]
  · rw [eqToHom_app, eqToHom_app, eqToHom_app, Functor.LaxMonoidal.comp_μ]
    show (μ J X Y ≫ J.map (𝟙 _)) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ J X Y
    rw [J.map_id, Category.comp_id, Category.comp_id, id_tensorHom_id, Category.id_comp]
  · show J.map W' = δ • J.map W
    rw [key W' W hb.symm, hs, add_sub_cancel_left, zpow_one]
  · refine CategoryTheory.Quotient.sound _ ⟨signature W' - signature W, Or.inl hδ, ?_⟩
    exact key W' W h.symm

end Anomaly

end Kirby

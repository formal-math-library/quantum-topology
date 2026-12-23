/-
Cobordisms form the free braided monoidal category on a factorizable anomaly-free BP Hopf algebra.
-/
import Canon.Kirby.HandlebodyPresentation.Proofs.Boundary
import Canon.Kirby.HandlebodyPresentation.Proofs.Equivalence
import Canon.Lemmas.HandleCalculus.FreeBPHopf.HandleFunctor

/-!
# The algebraic presentation of front boundaries

The front boundaries of 2-handlebodies form the free braided monoidal category on a factorizable,
anomaly-free BP Hopf algebra, in whichever form they are given
(`StatementNotions.exists_equivalence_of_map_eq_iff`).
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (μ_natural_left μ_natural_right)
open scoped MonObj ComonObj HopfObj

namespace Kirby

open HandlebodyCat HandleCalculus HandleCalculus.FreeBP FreeBPHopfCat PROB PROB.Presented

section Values

variable {H : BPHopfObj one}
  (hH : H.HasStructureMaps mulHandle unitHandle comulHandle counitHandle antipodeHandle
    ribbonHandle integralHandle cointegralHandle)
include hH

/-- The copairing of the handles is that of the diagrams. -/
theorem _root_.HandleCalculus.copairing_eq_of_hasStructureMaps : H.copairing = copairingHandle := by
  let := H.hopf
  obtain ⟨-, hη, hΔ, -, -, hv, -, -⟩ := hH
  rw [ribbonHandle_eq] at hv
  have hv' : H.ribbon.inv = ribbonHandleSigned false := by
    rw [← Category.comp_id H.ribbon.inv, ← ribbonHandleSigned_comp true, ← hv]
    exact Iso.inv_hom_id_assoc _ _
  rw [H.copairing_eq, hη, hΔ, hv, hv']
  rfl

/-- The two relations hold up to front boundary equivalence. -/
theorem _root_.HandleCalculus.boundaryRel_of_relation {X Y : FreeBPHopfCat} {f g : X ⟶ Y}
    (h : HomRel.WhiskerClosure FactorizableRelation f g) :
    boundaryRel ((handleFunctor H).map f) ((handleFunctor H).map g) := by
  induction h with
  | @of X Y f g h =>
    cases h with
    | factorizable =>
      change boundaryRel (H.copairing ≫ (H.integral ⊗ₘ 𝟙 one)) H.cointegral
      rw [copairing_eq_of_hasStructureMaps hH, hH.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2, tensorHom_id]
      exact (congrArg (boundaryRel · _) (congrArg (_ ≫ ·) (Category.comp_id _))).mp
        boundaryRel_trade
    | anomalyFree =>
      let := H.hopf
      change boundaryRel (η[one] ≫ H.ribbon.hom ≫ H.integral) (𝟙 (𝟙_ HandlebodyCat))
      obtain ⟨-, hη, -, -, -, hv, hl, -⟩ := hH
      rw [hη, hv, hl, ribbonHandle_eq]
      exact boundaryRel_blowUp
  | whiskerLeft Z _ ih =>
    rw [Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerLeft]
    exact HomRel.comp_left _ (HomRel.comp_right _ (HomRel.IsStableUnderWhisker.whiskerLeft _ ih))
  | whiskerRight Z _ ih =>
    rw [Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerRight]
    exact HomRel.comp_left _ (HomRel.comp_right _ (HomRel.IsStableUnderWhisker.whiskerRight _ ih))

/-- Front boundary equivalent 2-handlebodies come from morphisms that are equal in the quotient. -/
theorem _root_.HandleCalculus.quotient_map_eq_of_boundaryRel [(handleFunctor H).IsEquivalence]
    {X Y : FreeBPHopfCat} {f g : X ⟶ Y}
    (h : boundaryRel ((handleFunctor H).map f) ((handleFunctor H).map g)) :
    FreeFactorizableBPHopfCat.quotientFunctor.map f =
      FreeFactorizableBPHopfCat.quotientFunctor.map g := by
  let := H.hopf
  let e := (handleFunctor H).asEquivalence
  let : e.functor.Monoidal := (inferInstance : (handleFunctor H).Monoidal)
  let := e.inverseMonoidal
  let Q := FreeFactorizableBPHopfCat.quotientFunctor
  let J := e.inverse ⋙ Q
  have key : ∀ {A B : FreeBPHopfCat} (a : A ⟶ B), J.map ((handleFunctor H).map a) =
      Q.map (e.unitInv.app A) ≫ Q.map a ≫ Q.map (e.unit.app B) := fun {A B} a => by
    rw [← Q.map_comp, ← Q.map_comp]
    exact congrArg Q.map (e.inv_fun_map A B a)
  have rel : ∀ {A B : FreeBPHopfCat} {a b : A ⟶ B}, FactorizableRelation a b →
      J.map ((handleFunctor H).map a) = J.map ((handleFunctor H).map b) := fun {A B a b} hab => by
    rw [key, key, show Q.map a = Q.map b from CategoryTheory.Quotient.sound _ (.of hab)]
  obtain ⟨-, hη, -, -, -, hv, hl, hL⟩ := id hH
  have hf : J.map (copairingHandle ≫ integralHandle ▷ one ≫ (λ_ one).hom) =
      J.map cointegralHandle := by
    have h := rel .factorizable
    change J.map (H.copairing ≫ (H.integral ⊗ₘ 𝟙 one)) = J.map H.cointegral at h
    rw [copairing_eq_of_hasStructureMaps hH, hl, hL, tensorHom_id] at h
    refine Eq.trans ?_ h
    exact congrArg J.map (congrArg (_ ≫ ·) (Category.comp_id _))
  have hn : J.map (unitHandle ≫ ribbonHandleSigned true ≫ integralHandle) =
      J.map (𝟙 (𝟙_ HandlebodyCat)) := by
    have h := rel .anomalyFree
    change J.map (η[one] ≫ H.ribbon.hom ≫ H.integral) = J.map (𝟙 (𝟙_ HandlebodyCat)) at h
    rwa [hη, hv, hl, ribbonHandle_eq] at h
  have hJ := map_eq_of_boundaryRel J hf hn h
  rw [key, key] at hJ
  exact (cancel_mono _).1 ((cancel_epi _).1 hJ)

end Values

/-- The target of a full braided monoidal functor from 2-handlebodies that is surjective on objects
and identifies just the 2-handlebodies with equivalent front boundaries is the free braided monoidal
category on a factorizable, anomaly-free BP Hopf algebra.

Route: among front boundaries the axioms `(f)` and `(n)` are the trade around one strand and a
blow-up (`boundaryRel_trade`, `boundaryRel_blowUp`), so evaluation at the handles followed by the
given functor factors through the quotient, fully as both functors are full.  Conversely the inverse
of evaluation followed by the quotient satisfies the two identities, and the two generate front
boundary equivalence (`map_eq_of_boundaryRel`), so the factor is faithful. -/
theorem _root_.StatementNotions.exists_equivalence_of_map_eq_iff {C : Type*} [Category* C]
    [MonoidalCategory C] [BraidedCategory C] (B : HandlebodyCat ⥤ C) [B.Braided] [B.Full]
    [B.EssSurj]
    (hB : ∀ {X Y : HandlebodyCat} (f g : X ⟶ Y), B.map f = B.map g ↔ boundaryRel f g) :
    ∃ H : BPHopfObj one, H.HasStructureMaps mulHandle unitHandle comulHandle counitHandle
      antipodeHandle ribbonHandle integralHandle cointegralHandle ∧
      ∃ (Φ : FreeBPHopfCat ⥤ HandlebodyCat) (_ : Φ.Braided),
        BPHopfObj.IsMappedTo Φ FreeBPHopfCat.bpHopfObj H ∧ Φ.IsEquivalence ∧
          ∃ (Ψ : FreeFactorizableBPHopfCat ⥤ C) (_ : Ψ.Braided),
            (∃ e : FreeFactorizableBPHopfCat.quotientFunctor ⋙ Ψ ≅ Φ ⋙ B,
                NatTrans.IsMonoidal e.hom) ∧
              Nonempty (Ψ.obj FreeFactorizableBPHopfCat.gen ≅ B.obj one) ∧
              Ψ.IsEquivalence := by
  obtain ⟨H, hH, -, hall⟩ := exists_equivalence_freeBPHopfCat_proved
  let Φ := handleFunctor H
  have hmap := handleFunctor_isMappedTo H
  obtain ⟨⟨hE, -, -⟩, -⟩ := hall Φ hmap
  have := hE
  refine ⟨H, hH, Φ, inferInstance, hmap, hE, ?_⟩
  let G : FreeBPHopfCat ⥤ C := Φ ⋙ B
  let Q := FreeFactorizableBPHopfCat.quotientFunctor
  let Ψ : FreeFactorizableBPHopfCat ⥤ C :=
    CategoryTheory.Quotient.lift _ G fun _ _ _ _ h =>
      (hB _ _).2 (boundaryRel_of_relation hH h)
  let data : Ψ.CoreMonoidal :=
    { εIso := Functor.Monoidal.εIso G
      μIso := fun X Y => Functor.Monoidal.μIso G X.as Y.as
      μIso_hom_natural_left := fun {X Y} f Z => by
        obtain ⟨w, rfl⟩ := Q.map_surjective (X := X.as) (Y := Y.as) f
        exact μ_natural_left G w Z.as
      μIso_hom_natural_right := fun {X Y} Z f => by
        obtain ⟨w, rfl⟩ := Q.map_surjective (X := X.as) (Y := Y.as) f
        exact μ_natural_right G Z.as w
      associativity := fun X Y Z => Functor.LaxMonoidal.associativity G X.as Y.as Z.as
      left_unitality := fun X => Functor.LaxMonoidal.left_unitality G X.as
      right_unitality := fun X => Functor.LaxMonoidal.right_unitality G X.as }
  let _ : Ψ.Monoidal := data.toMonoidal
  let hΨ : Ψ.Braided :=
    { braided := fun X Y => Functor.LaxBraided.braided (F := G) X.as Y.as }
  refine ⟨Ψ, hΨ, ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun {A B} f => ?_),
      ⟨?_, fun X Y => ?_⟩⟩,
    ⟨Iso.refl _⟩, ?_⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Functor.LaxMonoidal.comp_ε]
    show (Functor.LaxMonoidal.ε G ≫ G.map (𝟙 _)) ≫ 𝟙 _ = Functor.LaxMonoidal.ε G
    rw [G.map_id, Category.comp_id]
    exact Category.comp_id _
  · rw [Functor.LaxMonoidal.comp_μ]
    show (Functor.LaxMonoidal.μ G X Y ≫ G.map (𝟙 _)) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ Functor.LaxMonoidal.μ G X Y
    rw [G.map_id, id_tensorHom_id]
    exact ((Category.comp_id _).trans (Category.comp_id _)).trans (Category.id_comp _).symm
  · have hfaith : Ψ.Faithful := ⟨fun {X Y f g} h => by
      obtain ⟨v, rfl⟩ := Q.map_surjective (X := X.as) (Y := Y.as) f
      obtain ⟨w, rfl⟩ := Q.map_surjective (X := X.as) (Y := Y.as) g
      exact quotient_map_eq_of_boundaryRel hH ((hB _ _).1 h)⟩
    have hfull : Ψ.Full := ⟨fun {X Y} f => by
      obtain ⟨w, rfl⟩ := G.map_surjective (X := X.as) (Y := Y.as) f
      exact ⟨Q.map w, rfl⟩⟩
    have hess : Ψ.EssSurj := ⟨fun Y => ⟨Q.obj (G.objPreimage Y), ⟨G.objObjPreimageIso Y⟩⟩⟩
    exact { }

end Kirby

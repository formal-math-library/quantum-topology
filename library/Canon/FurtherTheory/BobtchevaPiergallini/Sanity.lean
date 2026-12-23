/-
Tests for the functor of Bobtcheva and Piergallini.
-/
import Canon.FurtherTheory.BobtchevaPiergallini
import Canon.Kirby.HandlebodyGenerators.Sanity
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Laws
import Canon.Lemmas.HandleCalculus.FreeBPHopf.ReadBack.Presentation
import Canon.Lemmas.HandleCalculus.FreeBPHopf.ReadBack.StdMaps
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Laws.All
import Canon.Lemmas.FurtherNotions.BobtchevaPiergallini

/-!
# Tests for the functor of Bobtcheva and Piergallini

The functor carries the generating object to the solid torus and the structure morphisms to the
handles.  In linking colourings its product multiplies in order and its copairing is two hooked
arcs, and the curl of its ribbon morphism is positive.  It is an equivalence of categories.

A braided monoidal functor is monoidally isomorphic to it just when it carries the generating BP
Hopf algebra to one with the handles for structure morphisms.  There are others than the functor
itself.  The functor that sends the generator to the object `0`, which is a BP Hopf algebra too, is
none.
-/

namespace FurtherTheory.BobtchevaPiergalliniTests

open CategoryTheory MonoidalCategory Kirby HandlebodyCat FreeBPHopfCat HandleCalculus.FreeBP
open FurtherNotions.BobtchevaPiergallini
open scoped MonObj

variable {Φ Ψ : FreeBPHopfCat ⥤ HandlebodyCat} [Φ.Braided] [Ψ.Braided] {G : Type*} [Group G]

/-- **The generator goes to the solid torus**, the handlebody of genus one. -/
theorem functor_gen : (functor.1.obj gen).genus = 1 :=
  rfl

/-- The powers of the generator go to the other handlebodies, and tensor products to tensor products
without identifications. -/
theorem functor_obj (m n : ℕ) :
    functor.1.obj ⟨n⟩ = ⟨n⟩ ∧ Functor.LaxMonoidal.ε functor.1 = 𝟙 _ ∧
      Functor.LaxMonoidal.μ functor.1 ⟨m⟩ ⟨n⟩ = 𝟙 _ :=
  ⟨rfl, rfl, rfl⟩

/-- **The structure morphisms go to the handles.** -/
theorem functor_map :
    functor.1.map bpHopfObj.hopf.mul = mulHandle ∧
      functor.1.map bpHopfObj.hopf.one = unitHandle ∧
      functor.1.map bpHopfObj.hopf.comul = comulHandle ∧
      functor.1.map bpHopfObj.hopf.counit = counitHandle ∧
      functor.1.map bpHopfObj.hopf.antipode = antipodeHandle ∧
      functor.1.map bpHopfObj.ribbon.hom = ribbonHandle ∧
      functor.1.map bpHopfObj.integral = integralHandle ∧
      functor.1.map bpHopfObj.cointegral = cointegralHandle :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The product multiplies two transpositions in their order. -/
theorem functor_mul_order :
    pairColours (functor.1.map bpHopfObj.hopf.mul)
      [(1, Equiv.swap (0 : Fin 3) 1), (1, Equiv.swap 1 2)]
      [(1, Equiv.swap 0 1 * Equiv.swap 1 2)] :=
  Kirby.HandlebodyGeneratorsTests.mulHandle_order.1

/-- The unit is an arc without a curl: it takes a transposition for its colour and picks up nothing
on its way. -/
theorem functor_unit_charge :
    pairColours (functor.1.map bpHopfObj.hopf.one) [] [(Equiv.swap (0 : Fin 3) 1, 1)] :=
  Kirby.HandlebodyGeneratorsTests.unitHandle_charge

/-- **The copairing goes to two hooked arcs**: in every colouring by a group, what one of them picks
up on its way is inverse to the colour of the other. -/
theorem functor_copairing_colours (u v : G × G) :
    pairColours (functor.1.map bpHopfObj.copairing) [] [u, v] ↔
      u.1 = v.2 * v.1 * v.2⁻¹ * v.1⁻¹ * v.2⁻¹ ∧ u.2 = v.2 * v.1⁻¹ * v.2⁻¹ := by
  have h : functor.1.map bpHopfObj.copairing = BP.handleAlgebra.copairing :=
    congrFun (congrFun (congrFun (structureHandle_eq BP.handleAlgebra_hasStructureMaps) 0) 2)
      .copairing
  exact h ▸ BP.pairColours_copairing u v

/-- **The curl of the ribbon morphism is positive**: with the unit below and the integral form above
it becomes the 2-handlebody of an unknot of framing one, whose signature is one. -/
theorem functor_signature :
    signature (functor.1.map (bpHopfObj.hopf.one ≫ bpHopfObj.ribbon.hom ≫ bpHopfObj.integral)) =
      1 :=
  Kirby.HandlebodyGeneratorsTests.ribbonHandle_framing

/-- A functor that is monoidally isomorphic to one carries the same BP Hopf algebras to each other. -/
theorem isMappedTo_of_iso {C D : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [Category* D] [MonoidalCategory D] [BraidedCategory D] {E F : C ⥤ D} [E.Monoidal] [F.Monoidal]
    {X : C} {Y : D} {A : BPHopfObj X} {B : BPHopfObj Y} (e : E ≅ F) [NatTrans.IsMonoidal e.hom]
    (h : A.IsMappedTo F B) : A.IsMappedTo E B := by
  obtain ⟨i, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  have hδ : e.hom.app (X ⊗ X) ≫ Functor.OplaxMonoidal.δ F X X =
      Functor.OplaxMonoidal.δ E X X ≫ (e.hom.app X ⊗ₘ e.hom.app X) := by
    rw [← cancel_epi (Functor.LaxMonoidal.μ E X X), Functor.Monoidal.μ_δ_assoc,
      NatTrans.IsMonoidal.tensor_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  have hη : e.hom.app (𝟙_ C) ≫ Functor.OplaxMonoidal.η F = Functor.OplaxMonoidal.η E := by
    rw [← cancel_epi (Functor.LaxMonoidal.ε E), Functor.Monoidal.ε_η,
      NatTrans.IsMonoidal.unit_assoc, Functor.Monoidal.ε_η]
  refine ⟨e.app X ≪≫ i, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Iso.trans_hom, Iso.app_hom, ← tensorHom_comp_tensorHom, Category.assoc]
  · rw [e.hom.naturality_assoc, NatTrans.IsMonoidal.tensor_assoc, h₁]
  · rw [e.hom.naturality_assoc, NatTrans.IsMonoidal.unit_assoc, h₂]
  · rw [← reassoc_of% hδ, e.hom.naturality_assoc, h₃]
  · rw [← h₄, ← hη, e.hom.naturality_assoc]
  · rw [e.hom.naturality_assoc, h₅]
  · rw [e.hom.naturality_assoc, h₆]
  · rw [← h₇, ← hη, e.hom.naturality_assoc]
  · rw [e.hom.naturality_assoc, NatTrans.IsMonoidal.unit_assoc, h₈]
  · rw [← reassoc_of% hδ, e.hom.naturality_assoc, NatTrans.IsMonoidal.unit_assoc, h₉]

/-- **The functor of the source**: it carries the generating BP Hopf algebra to one on the solid
torus, whose structure morphisms are the handles. -/
theorem isBobtchevaPiergallini_iff : IsBobtchevaPiergallini Φ ↔
    ∃ H : BPHopfObj one, H.HasStructureMaps mulHandle unitHandle comulHandle counitHandle
      antipodeHandle ribbonHandle integralHandle cointegralHandle ∧ bpHopfObj.IsMappedTo Φ H := by
  refine ⟨fun ⟨e, _⟩ => ⟨_, BP.handleAlgebra_hasStructureMaps, isMappedTo_of_iso e ?_⟩,
    fun ⟨_, hH, h⟩ => exists_iso_evalFunctor (structureHandle_eq hH) structureHandle_relation h⟩
  suffices h : ∀ (J : {a b : ℕ} → Op a b → ((HandlebodyCat.mk a) ⟶ ⟨b⟩))
      (_ : @J = @opValue BP.handleAlgebra) (hR : ∀ {a b : ℕ} {f g : PROB.Word Op a b},
        Relation a b f g → evalWord J f = evalWord J g),
      bpHopfObj.IsMappedTo (evalFunctor J hR) BP.handleAlgebra from
    h _ (structureHandle_eq BP.handleAlgebra_hasStructureMaps) structureHandle_relation
  rintro _ rfl _
  exact handleFunctor_isMappedTo _

/-- **The functor is unique** up to a monoidal isomorphism, and every functor that is monoidally
isomorphic to one is one. -/
theorem isBobtchevaPiergallini_iff_of_isBobtchevaPiergallini (h : IsBobtchevaPiergallini Φ) :
    IsBobtchevaPiergallini Ψ ↔ ∃ e : Ψ ≅ Φ, NatTrans.IsMonoidal e.hom := by
  obtain ⟨e, _⟩ := h
  exact ⟨fun ⟨e', _⟩ => ⟨e' ≪≫ e.symm, inferInstanceAs (NatTrans.IsMonoidal (e'.hom ≫ e.inv))⟩,
    fun ⟨e', _⟩ => ⟨e' ≪≫ e, inferInstanceAs (NatTrans.IsMonoidal (e'.hom ≫ e.hom))⟩⟩

/-- **The functor is an equivalence**: the structure morphisms and the axioms of a BP Hopf algebra
present 4-dimensional 2-handlebodies. -/
theorem isEquivalence (h : IsBobtchevaPiergallini Φ) : Φ.IsEquivalence := by
  obtain ⟨H, hH, h⟩ := isBobtchevaPiergallini_iff.1 h
  let := bpHopfObj.hopf
  let K := RibbonData.ofBP bpHopfObj
  exact ((presentation_of_opsData hH K.opsData (stdMaps_of_generators _ rfl rfl rfl rfl
    (fun _ _ _ => rfl) (fun _ => rfl) rfl fun _ _ => rfl)
      (K.opsData.layeredLaws K.opsLaws)).2 Φ h).1.1

/-- An automorphism of each handlebody: the ribbon morphism of the solid torus. -/
noncomputable def curl : (n : ℕ) → ((HandlebodyCat.mk n) ≅ ⟨n⟩)
  | 1 => BP.handleAlgebra.ribbon
  | _ => Iso.refl _

/-- **The functor is not unique on the nose**: with the solid torus turned by the ribbon morphism
the unit gets a curl. -/
theorem exists_isBobtchevaPiergallini_ne :
    ∃ (Φ : FreeBPHopfCat ⥤ HandlebodyCat) (_ : Φ.Braided), IsBobtchevaPiergallini Φ ∧
      Φ ≠ functor.1 := by
  let e := functor.1.isoCopyObj functor.1.obj fun X => curl X.rank
  let := Functor.Monoidal.transport e
  have hm := Functor.Monoidal.natTransIsMonoidal_of_transport e
  refine ⟨_, { toMonoidal := this, braided := (Functor.LaxBraided.ofNatIso e).braided }, ⟨e.symm,
    inferInstanceAs (NatTrans.IsMonoidal e.inv)⟩, fun h => ?_⟩
  have h : 𝟙 _ ≫ unitHandle ≫ BP.handleAlgebra.ribbon.hom = 𝟙 _ ≫ unitHandle ≫ 𝟙 _ :=
    Functor.congr_hom h bpHopfObj.hopf.one
  rw [Category.id_comp, Category.id_comp, Category.comp_id,
    BP.handleAlgebra_hasStructureMaps.2.2.2.2.2.1] at h
  exact Kirby.HandlebodyGeneratorsTests.ribbonHandle_unit h

/-- The generator does not go to the ball. -/
theorem not_isBobtchevaPiergallini_of_iso_unit (e : Φ.obj gen ≅ 𝟙_ HandlebodyCat) :
    ¬ IsBobtchevaPiergallini Φ := fun ⟨e', _⟩ =>
  BP.isEmpty_one_iso_unit.false ((e'.app gen).symm ≪≫ e)

/-- **Not every braided monoidal functor is one**: there is the functor that carries the generating
algebra to the trivial one on the ball. -/
theorem exists_not_isBobtchevaPiergallini :
    ∃ (Φ : FreeBPHopfCat ⥤ HandlebodyCat) (_ : Φ.Braided), ¬ IsBobtchevaPiergallini Φ :=
  let ⟨Φ, i, e, _⟩ := exists_isMappedTo (BP.unitAlgebra (C := HandlebodyCat))
  ⟨Φ, i, not_isBobtchevaPiergallini_of_iso_unit e⟩

end FurtherTheory.BobtchevaPiergalliniTests

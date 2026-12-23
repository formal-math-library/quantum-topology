import Canon.AlgebraicTopology.KTheory.StableCategory.Exact
import Canon.AlgebraicTopology.KTheory.StableCategory.Exact.Sequence
import Canon.AlgebraicTopology.KTheory.StableCategory.Exact.Sanity


universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  SSet SSet.ExactSequenceSanity

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.KTheory.StableCategory.Exact

def InitialIsZero : Prop :=
  ∀ E : SSet.{u}, IsStableCategory E → ∀ v : E _⦋0⦌, IsHomInitial E v → IsZeroVertex E v


def homSpaceMap {X Y : SSet.{u}} (f : X ⟶ Y) (a b : X _⦋0⦌) :
    homSpace X a b ⟶ homSpace Y (f.app _ a) (f.app _ b) :=
  pullback.map _ _ _ _ ((ihom Δ[1]).map f) (𝟙 Δ[0]) (f ⊗ₘ f)
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, ← ihom.ev_naturality, lift_whiskerLeft_assoc,
          comp_lift_assoc, comp_const, Category.comp_id, Category.id_comp, Functor.id_obj])
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, const_comp, Category.id_comp])

instance {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] (a b : X _⦋0⦌) : IsIso (homSpaceMap f a b) := by
  unfold homSpaceMap
  have : IsIso (f ⊗ₘ f) := inferInstance
  have : IsIso (𝟙 (Δ[0] : SSet.{u})) := inferInstance
  have : IsIso ((ihom Δ[1]).map f) := inferInstance
  apply pullback.map_isIso

theorem trivialFibrations_toUnit_of_iso {H H' : SSet.{u}} (e : H ≅ H')
    (h : trivialFibrations (toUnit H)) : trivialFibrations (toUnit H') := by
  rw [show toUnit H' = e.inv ≫ toUnit H from Subsingleton.elim _ _]
  exact (MorphismProperty.monomorphisms _).rlp.comp_mem _ _ (MorphismProperty.rlp_of_isIso _ _) h

theorem isHomInitial_of_iso {P Q : SSet.{u}} (e : P ≅ Q) {v : P _⦋0⦌}
    (h : IsHomInitial P v) : IsHomInitial Q (e.hom.app _ v) := by
  intro w
  obtain ⟨w, rfl⟩ : ∃ w', e.hom.app _ w' = w :=
    ⟨e.inv.app _ w, by simp only [Iso.inv_hom_id_app_apply]⟩
  exact trivialFibrations_toUnit_of_iso (asIso (homSpaceMap e.hom v w)) (h w)


theorem small_empty (n : SimplexCategoryᵒᵖ) : Small.{w} (empty.{u}.obj n) := by
  change Small.{w} PEmpty.{u + 1}
  exact Countable.toSmall _

theorem sub_ihom_empty (Y : SSet.{u}) : Subterminal ((ihom empty.{u}).obj Y) :=
  fun _ _ _ => uncurry_injective (by ext _ ⟨x, _⟩; exact PEmpty.elim x)

def isTerminalIhomEmpty (Y : SSet.{u}) : IsTerminal ((ihom empty.{u}).obj Y) :=
  IsTerminal.ofUniqueHom (fun _ => curry (fst _ _ ≫ emptyDiagram Y))
    (fun _ _ => sub_ihom_empty Y _ _)

theorem isIso_of_isTerminal_of_sub {A P : SSet.{u}} (f : A ⟶ P) (hA : IsTerminal A)
    (hP : Subterminal P) : IsIso f :=
  ⟨hA.from P, hA.hom_ext _ _, hP _ _⟩

theorem isHomInitial_coconeApex_of_empty {E : SSet.{u}} (p : empty.{u} ⟶ E)
    {c : (coconeSpace p) _⦋0⦌} (hc : IsColimitCocone c) : IsHomInitial E (coconeApex c) := by
  have : IsIso (lift ((ihom empty.{u}).map (E.evVertex 0)) ((ihom empty.{u}).map (E.evVertex 1)))
    := isIso_of_isTerminal_of_sub _ (isTerminalIhomEmpty _)
      (sub_tensor (sub_ihom_empty _) (sub_ihom_empty _))
  exact isHomInitial_of_iso (asIso (pullback.snd _ _ : coconeSpace p ⟶ E)) hc


theorem sub_coconeSpace {K : SSet.{u}} (p : K ⟶ Δ[0]) : Subterminal (coconeSpace p) :=
  sub_pullback (sub_ihom (sub_ihom sub_point)) sub_point

def coconePoint {K : SSet.{u}} (p : K ⟶ Δ[0]) : Δ[0] ⟶ coconeSpace p :=
  pullback.lift (ptIhom (ptIhom (𝟙 _))) (𝟙 _)
    (sub_tensor (sub_ihom (sub_ihom sub_point)) (sub_ihom (sub_ihom sub_point)) _ _)

theorem isColimitCocone_point {K : SSet.{u}} (p : K ⟶ Δ[0]) (c : (coconeSpace p) _⦋0⦌) :
    IsColimitCocone c :=
  (terminal_initial (sub_coconeSpace p) (coconePoint p) c).2

theorem isPresentable_stdSimplex_zero : SSet.IsPresentable.{w} (Δ[0] : SSet.{u}) := by
  refine ⟨inferInstance, fun K _ p => ⟨yonedaEquiv (coconePoint p), isColimitCocone_point p _⟩,
    fun a b => ⟨homSpace Δ[0] a b, fun n => ?_, 𝟙 _, isWeakEquivalence_of_isIso _⟩,
    Cardinal.aleph0, ∅, Cardinal.isRegular_aleph0, Countable.toSmall _, fun _ h => h.elim,
    fun x => ⟨empty, small_empty, emptyDiagram _,
      yonedaEquiv (coconePoint _), fun k => PEmpty.elim k, isColimitCocone_point _ _,
      simplex_eq sub_point _ _⟩⟩
  have : Subsingleton ((homSpace (Δ[0] : SSet.{u}) a b).obj n) :=
    ⟨simplex_eq (n := n.unop.len) (sub_homSpace sub_point a b)⟩
  exact Countable.toSmall _

theorem preservesSmallColimits_id (X : SSet.{u}) : PreservesSmallColimits.{w} (𝟙 X) := by
  intro K _ p c hc
  rw [MapsToColimit, Category.comp_id]
  exact ⟨c, by simp, rfl, hc⟩


theorem isCofiberUniversal_stdSimplex_zero_of (h : InitialIsZero.{u}) :
    IsCofiberUniversal (fun E => SSet.IsPresentable.{w} E ∧ IsStableCategory E)
      (fun _ _ F => PreservesSmallColimits.{w} F) (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0]) := by
  intro E hE
  have hΦ : hoFunctor.map ((pre (𝟙 (Δ[0] : SSet.{u}))).app E) = 𝟙 _ := by
    rw [MonoidalClosed.pre_id, NatTrans.id_app, CategoryTheory.Functor.map_id]
  refine ⟨fun _ _ _ _ => bijective_map_of_eq_id _ hΦ _ _, fun G' hG' =>
    ⟨fun _ => ⟨G', hG', ⟨isoObjOfEqId _ hΦ _⟩⟩, fun _ a => ?_⟩⟩
  obtain ⟨c', hapex, -, hc'⟩ := hG' empty small_empty (emptyDiagram _)
    (yonedaEquiv (coconePoint _)) (isColimitCocone_point _ _)
  have hz := h E hE.2 _ (isHomInitial_coconeApex_of_empty _ hc')
  rw [hapex] at hz
  convert hz using 2
  exact simplex_eq sub_point _ _

theorem exactSequence_stdSimplex_zero_of (h : InitialIsZero.{u}) :
    IsPresentableExactSequence.{w} (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0]) where
  isPresentable := ⟨isPresentable_stdSimplex_zero, isPresentable_stdSimplex_zero,
    isPresentable_stdSimplex_zero⟩
  isStable := ⟨isStableCategory_stdSimplex_zero, isStableCategory_stdSimplex_zero,
    isStableCategory_stdSimplex_zero⟩
  preserves := ⟨preservesSmallColimits_id _, preservesSmallColimits_id _⟩
  fullyFaithful := isFullyFaithfulMap_id_stdSimplex_zero
  comp_zero _ := zero_point _
  universal := isCofiberUniversal_stdSimplex_zero_of h

def verdierQuotient_stdSimplex_zero_of (h : InitialIsZero.{u}) :
    PresentableVerdierQuotient.{w} (𝟙 (Δ[0] : SSet.{u})) :=
  ⟨Δ[0], 𝟙 _, exactSequence_stdSimplex_zero_of h⟩

end HT.Witnesses.AlgebraicTopology.KTheory.StableCategory.Exact

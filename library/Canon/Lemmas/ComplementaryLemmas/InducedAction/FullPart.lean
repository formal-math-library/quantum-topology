import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.InfinityCat.EquivalencePullback
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.PrLLimits.InvertiblePart
import Canon.Lemmas.InfinityCat.PresentableTensor.FullParts
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.InfinityCat.TransportNaturality

/-!
# Full parts of left-tensored infinity-categories

Let `M` be left tensored over `A`.  A set of families of `M` that contains the start of a
coCartesian edge exactly when it contains its end spans an infinity-category that is left tensored
over `A` too.

## Main results

* `ComplementaryLemmas.InducedAction.isLeftTensored_fullSubcomplex`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace ComplementaryLemmas.InducedAction

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {P : Set (M _⦋0⦌)}

/-- The product of an infinity-category with the fibre of a full part is a full part of the product
with the fibre. -/
theorem exists_isIso_tensor_fibre (B : SSet.{u}) (q : M ⟶ A) (P : Set (M _⦋0⦌)) (s : A _⦋0⦌) :
    ∃ b : B ⊗ (fibre ((InfinityCat.fullSubcomplex M P).ι ≫ q) s : SSet.{u}) ⟶
        (InfinityCat.fullSubcomplex (B ⊗ (fibre q s : SSet.{u})) {x | x.2.1 ∈ P} : SSet.{u}),
      IsIso b ∧ b ≫ (InfinityCat.fullSubcomplex _ _).ι =
        B ◁ fibreMap (InfinityCat.fullSubcomplex M P).ι rfl s := by
  let R : Set ((B ⊗ (fibre q s : SSet.{u}) : SSet.{u}) _⦋0⦌) := {x | x.2.1 ∈ P}
  let b := Subcomplex.lift (B ◁ fibreMap (p := (InfinityCat.fullSubcomplex M P).ι ≫ q) (q := q)
    (InfinityCat.fullSubcomplex M P).ι rfl s) (range_le_fullSubcomplex (P := R) _ fun x =>
      (vertex_mem_fullSubcomplex_iff _).1 x.2.1.2)
  let ν₀ : (InfinityCat.fullSubcomplex _ R : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex M P : SSet.{u}) :=
    Subcomplex.lift ((InfinityCat.fullSubcomplex _ R).ι ≫ snd _ _ ≫ (fibre q s).ι)
      (range_le_fullSubcomplex _ fun x => (vertex_mem_fullSubcomplex_iff (P := R) _).1 x.2)
  let ν₁ : (InfinityCat.fullSubcomplex _ R : SSet.{u}) ⟶
      (fibre ((InfinityCat.fullSubcomplex M P).ι ≫ q) s : SSet.{u}) :=
    Subcomplex.lift ν₀ (range_le_fibre _ _ _ (by
      rw [← Category.assoc, Subcomplex.lift_ι, Category.assoc, Category.assoc, fibre_ι_comp,
        comp_const, comp_const]))
  exact ⟨b, ⟨lift ((InfinityCat.fullSubcomplex _ R).ι ≫ fst _ _) ν₁, rfl, rfl⟩, rfl⟩

/-- A set of families that contains the start of a coCartesian edge exactly when it contains its end
is closed under isomorphisms. -/
theorem mem_of_vertexIso {S : SSet.{u}} [Quasicategory M] [Quasicategory S] {q : M ⟶ S}
    [InnerFibration q]
    (hP : ∀ e : M _⦋1⦌, IsCoCartesianEdge q e → (M.δ 1 e ∈ P ↔ M.δ 0 e ∈ P)) {x y : M _⦋0⦌}
    (h : M.VertexIso x y) (hx : x ∈ P) : y ∈ P := by
  obtain ⟨m⟩ := h
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq m.hom
  have hinv : M.IsInvertibleEdge ε.edge := by
    rw [isInvertibleEdge_iff_isIso_homMk, hε]
    exact ⟨m.inv, m.hom_inv_id, m.inv_hom_id⟩
  obtain ⟨I⟩ :=
    IsInvertibleEdge.nonempty_invStruct (CobordismGeneral.Localisation.isInvertibleEdge_mk' hinv)
  have := (hP ε.edge (isCoCartesianEdge_of_invStruct q ⟨I⟩)).1
  rw [ε.src_eq, ε.tgt_eq] at this
  exact this hx

/-- **Full parts.**  If a set of families of `M` contains the start of a coCartesian edge exactly
when it contains its end, then the full part of `M` on it is left tensored. -/
theorem isLeftTensored_fullSubcomplex (hr : IsLeftTensored p r)
    (hP : ∀ e : M _⦋1⦌, IsCoCartesianEdge (r ≫ p) e → (M.δ 1 e ∈ P ↔ M.δ 0 e ∈ P)) :
    IsLeftTensored p ((InfinityCat.fullSubcomplex M P).ι ≫ r) := by
  have hM := hr.isCoCartesianFibration
  have := hM.1
  have := hr.isDeltaMonoidal.isCoCartesianFibration.1
  have := hr.isIsofibration.1
  have := quasicategory_nDelta_one.{u}
  have hP' : IsPushforwardClosed (r ≫ p) P := fun e he => (hP e he).1
  have hN := isCoCartesianFibration_fullSubfamily hM hP'
  have := hN.1
  refine ⟨hr.isDeltaMonoidal, hr.isIsofibration.comp_fullSubcomplex_ι fun e he hx =>
      mem_of_vertexIso hP (nonempty_hoIso_of_edge e he) hx, hN,
    fun e he => hr.isCoCartesianEdge_map _ (isCoCartesianEdge_of_fullSubfamily hM hP' he),
    fun n => ?_⟩
  obtain ⟨F, hF, hE⟩ := hr.segal n
  obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hN
    (NDelta.lastVertexEdge n)
  have hFP : ∀ x : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) _⦋0⦌,
      x.1 ∈ P ↔ (F.app _ x).1 ∈ P := fun x => by
    obtain ⟨e, h₁, h₀, -, he⟩ := hF.exists_isCoCartesianEdge x
    rw [← h₁, ← h₀]
    exact hP e he
  obtain ⟨θ, hθ, hθι⟩ := exists_isIso_fibre_fullSubfamily (r ≫ p) P (NDelta.pt fun _ => ⦋n⦌)
  obtain ⟨b, hb, hbι⟩ := exists_isIso_tensor_fibre
    (fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) (r ≫ p) P (NDelta.pt fun _ => ⦋0⦌)
  obtain ⟨_, _, -⟩ := id hE
  obtain ⟨E, hE', hEe⟩ := exists_isEquivalence_restrict_of_iff hE
    (P := {x | x.1 ∈ P}) (Q := {x | x.2.1 ∈ P}) hFP fun x y hxy hx =>
      mem_of_vertexIso hP (nonempty_hoIso_map (snd _ _ ≫ (fibre (r ≫ p) _).ι) hxy) hx
  have : Quasicategory (fibre ((InfinityCat.fullSubcomplex M P).ι ≫ r ≫ p)
      (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre ((InfinityCat.fullSubcomplex M P).ι ≫ r ≫ p)
      (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) :=
    quasicategory_fibre _ _
  have := quasicategory_of_iso (asIso b).symm
  refine ⟨G, hG, isEquivalence_of_comparison (a := θ ≫ E) (b := b)
    ((isEquivalence_of_isIso θ).comp hEe) (isEquivalence_of_isIso b) ?_⟩
  have h := (hG.areNaturallyEquivalent_comp_fibreMap hM (InfinityCat.fullSubcomplex M P).ι rfl
    (fun e he => isCoCartesianEdge_of_fullSubfamily hM hP' he) hF).symm.lift
      (fibreMap ((InfinityCat.fullSubcomplex M P).ι ≫ r) rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌))
  have hθ' : θ ≫ (InfinityCat.fullSubcomplex _ _).ι =
      fibreMap (InfinityCat.fullSubcomplex M P).ι rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌) :=
    (cancel_mono (fibre (r ≫ p) _).ι).1 hθι
  rw [Category.assoc, hE', reassoc_of% hθ', hbι]
  exact h

end ComplementaryLemmas.InducedAction

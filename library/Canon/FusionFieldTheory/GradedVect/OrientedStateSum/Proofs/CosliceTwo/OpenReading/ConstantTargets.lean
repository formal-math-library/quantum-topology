/-
Chains are invisible to essentially constant targets.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ChainValues
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerAnodyne
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Chains are invisible to essentially constant targets

A simplicial space into which restriction along every vertex of a simplex is a weak equivalence
restricts by trivial fibrations along horns, since a union of faces at a common vertex is built
from these, and so along all anodyne extensions.  Applied to the second direction of a fibrant
diagram all whose maps are weak equivalences, maps out of the products with the chains into the
interval are maps out of either end.

## Main results

* `FusionFieldTheory.CosliceTwo.restrictionEquivalences_of_anodyne`: anodyne extensions restrict
  by trivial fibrations.
* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_precomp_atChain`: **chains are invisible to an
  essentially constant target.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.stdSimplex (face face_inter_face)
open SSet.modelCategoryQuillen (J)
open Canon (discreteSpace discreteSpaceMap IsInjectivelyFibrant IsWeakEquivalence mapSpace)
open FusionFieldTheory.Codiagonal (pairIndex)

universe u

noncomputable section

namespace FusionFieldTheory.CosliceTwo

section Anodyne

variable {X : Canon.SimplicialSpace.{u}} (hF : X.IsDiscretelyFibrant)
  (hv : ∀ (b : ℕ) (v : Fin (b + 1)), IsWeakEquivalence (mapSpace.precomp
    (discreteSpaceMap (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ v))) X))

include hF hv

/-- A vertex includes into a face containing it by a restriction equivalence. -/
theorem restrictsEquivalently_vertex {n : ℕ} {T : Finset (Fin (n + 1))} {v : Fin (n + 1)}
    (h : v ∈ T) : X.RestrictsEquivalently (face {v}) (face T) := by
  obtain ⟨c, hc⟩ : ∃ c, T.card = c + 1 :=
    Nat.exists_eq_add_one.2 (Finset.card_pos.2 ⟨v, h⟩)
  let o := T.orderEmbOfFin hc
  let f : (⦋c⦌ : SimplexCategory) ⟶ ⦋n⦌ := SimplexCategory.Hom.mk o.toOrderHom
  have : Mono f := SimplexCategory.mono_iff_injective.2 o.injective
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 ((T.image_orderEmbOfFin_univ hc).symm ▸ h)
  let p : (⦋0⦌ : SimplexCategory) ⟶ ⦋c⦌ := SimplexCategory.const ⦋0⦌ ⦋c⦌ k
  have : Mono p :=
    SimplexCategory.mono_iff_injective.2 fun i j _ ↦ Subsingleton.elim (α := Fin 1) i j
  have := Canon.mono_stdSimplexMap.{u} p
  have hp : X.restrictionEquivalences
      (inv (SSet.Subcomplex.toRange (SSet.stdSimplex.{u}.map p)) ≫ SSet.stdSimplex.{u}.map p) :=
    Canon.SimplicialSpace.restrictionEquivalences_comp
      (Canon.SimplicialSpace.restrictionEquivalences_of_isIso X _)
      ((hF.restrictionEquivalences_iff _).2 (hv c k))
  have e : inv (SSet.Subcomplex.toRange (SSet.stdSimplex.{u}.map p)) ≫ SSet.stdSimplex.{u}.map p =
      (SSet.Subcomplex.range (SSet.stdSimplex.{u}.map p)).ι :=
    (IsIso.inv_comp_eq _).2 (SSet.Subcomplex.toRange_ι _).symm
  rw [e] at hp
  have key := Canon.SimplicialSpace.restrictsEquivalently_image f _ hp
  rw [← SSet.Subcomplex.range_comp, ← SSet.stdSimplex.{u}.map_comp,
    Canon.SimplicialSpace.range_stdSimplexMap, Canon.SimplicialSpace.range_stdSimplexMap] at key
  have hpf : Finset.univ.image (p ≫ f).toOrderHom = {v} := Finset.ext fun x ↦ by
    rw [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact hk
    · rintro rfl
      exact ⟨0, Finset.mem_univ _, hk⟩
  rw [show Finset.univ.image f.toOrderHom = T from T.image_orderEmbOfFin_univ hc, hpf] at key
  exact key

/-- A vertex includes into a union of faces containing it by a restriction equivalence. -/
theorem restrictsEquivalently_star {n : ℕ} {v : Fin (n + 1)} {ι : Type*} {S : Finset ι}
    (hS : S.Nonempty) : ∀ T : ι → Finset (Fin (n + 1)), (∀ i ∈ S, v ∈ T i) →
      X.RestrictsEquivalently (face {v}) (S.sup fun i ↦ face (T i)) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton i =>
    intro T hT
    rw [Finset.sup_singleton]
    exact restrictsEquivalently_vertex hF hv (hT i (Finset.mem_singleton_self i))
  | cons i S _ _ ih =>
    intro T hT
    have hi := hT i (Finset.mem_cons_self i S)
    have hS' : ∀ j ∈ S, v ∈ T j := fun j hj ↦ hT j (Finset.mem_cons_of_mem hj)
    have h₂ := ih (fun j ↦ T j ⊓ T i) fun j hj ↦ Finset.mem_inter.2 ⟨hS' j hj, hi⟩
    have e : (S.sup fun j ↦ (face (T j ⊓ T i) : (Δ[n] : SSet.{u}).Subcomplex)) =
        (S.sup fun j ↦ face (T j)) ⊓ face (T i) := by
      rw [Finset.apply_sup_eq_sup_comp (· ⊓ face (T i))
        (fun _ _ ↦ Canon.SimplicialSpace.subcomplex_sup_inf _ _ _) (bot_inf_eq _)]
      exact Finset.sup_congr rfl fun j _ ↦ (face_inter_face _ _).symm
    rw [e] at h₂
    rw [Finset.sup_cons, sup_comm]
    exact (ih T hS').trans
      (h₂.of_trans_right hF inf_le_right (restrictsEquivalently_vertex hF hv hi)).sup

/-- Restriction along a horn is a trivial fibration. -/
theorem restrictionEquivalences_horn (m : ℕ) (i : Fin (m + 2)) :
    X.restrictionEquivalences (Λ[m + 1, i] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι := by
  have hS : ({i}ᶜ : Finset (Fin (m + 2))).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
    omega
  have hh := restrictsEquivalently_star hF hv (v := i) hS (fun j ↦ {j}ᶜ) fun j hj ↦ by
    simpa [eq_comm] using hj
  have e : (({i}ᶜ : Finset (Fin (m + 2))).sup fun j ↦
      (face {j}ᶜ : (Δ[m + 1] : SSet.{u}).Subcomplex)) = Λ[m + 1, i] := by
    rw [SSet.horn_eq_iSup, Finset.sup_eq_iSup]
    simp [iSup_subtype]
  rw [e] at hh
  have hle : (Λ[m + 1, i] : (Δ[m + 1] : SSet.{u}).Subcomplex) ≤ face Finset.univ := by
    rw [SSet.stdSimplex.face_univ]
    exact le_top
  obtain ⟨_, key⟩ := hh.of_trans_right hF hle
    (restrictsEquivalently_vertex hF hv (Finset.mem_univ i))
  have : IsIso (face Finset.univ : (Δ[m + 1] : SSet.{u}).Subcomplex).ι := by
    have htop : (face Finset.univ : (Δ[m + 1] : SSet.{u}).Subcomplex) = ⊤ :=
      SSet.stdSimplex.face_univ _
    rw [htop]
    infer_instance
  have h := Canon.SimplicialSpace.restrictionEquivalences_comp key
    (Canon.SimplicialSpace.restrictionEquivalences_of_isIso X
      (face Finset.univ : (Δ[m + 1] : SSet.{u}).Subcomplex).ι)
  rwa [SSet.Subcomplex.homOfLE_ι] at h

/-- **Restriction along an anodyne extension is a trivial fibration** as soon as restriction along
the vertices of the simplices is a weak equivalence. -/
theorem restrictionEquivalences_of_anodyne {K L : SSet.{u}} {c : K ⟶ L}
    (hc : SSet.anodyneExtensions c) : X.restrictionEquivalences c := by
  refine Canon.SimplicialSpace.restrictionEquivalences_of_llp_rlp ?_ hc
  rintro _ _ _ hh
  simp only [J, MorphismProperty.iSup_iff] at hh
  obtain ⟨m, ⟨i⟩⟩ := hh
  exact restrictionEquivalences_horn hF hv m i

end Anodyne

/-- The diagram of pairs of numbers of steps constant in the first. -/
abbrev secondEntry : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SimplexCategoryᵒᵖ :=
  (Pi.eval (fun _ : Fin 2 ↦ SimplexCategory) 1).op

/-- The discrete diagram of a simplicial set along the second entry. -/
abbrev alongSecond {K L : SSet.{0}} (c : K ⟶ L) :
    secondEntry ⋙ discreteSpace K ⟶ secondEntry ⋙ discreteSpace L :=
  Functor.whiskerLeft secondEntry (discreteSpaceMap c)

/-- A pair of a map into a pair without steps in the second entry and a map of the second entries
is a map into the pair. -/
def cornerEquiv (a b : SimplexCategory) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (op (pairIndex a ⦋0⦌) ⟶ q) × (SSet.stdSimplex.{0}.obj b).obj (secondEntry.obj q) ≃
      (op (pairIndex a b) ⟶ q) where
  toFun z := Quiver.Hom.op (Fin.cases (z.1.unop 0)
    fun i ↦ Fin.cases (SSet.stdSimplex.objEquiv z.2) (fun j ↦ j.elim0) i : q.unop ⟶ pairIndex a b)
  invFun g := (Quiver.Hom.op (Fin.cases (g.unop 0)
    fun i ↦ Fin.cases (SimplexCategory.const (q.unop 1) ⦋0⦌ 0) (fun j ↦ j.elim0) i :
      q.unop ⟶ pairIndex a ⦋0⦌), SSet.stdSimplex.objEquiv.symm (g.unop 1))
  left_inv z := Prod.ext (Quiver.Hom.unop_inj (funext fun i ↦ by
    fin_cases i
    · rfl
    · exact SimplexCategory.isTerminalZero.hom_ext _ _)) (Equiv.symm_apply_apply _ _)
  right_inv g := Quiver.Hom.unop_inj (funext fun i ↦ by
    fin_cases i
    · rfl
    · exact Equiv.apply_symm_apply _ _)

/-- The pairs of maps are natural. -/
theorem cornerEquiv_naturality (a b : SimplexCategory) {q q' : (Fin 2 → SimplexCategory)ᵒᵖ}
    (u : q ⟶ q') (x : op (pairIndex a ⦋0⦌) ⟶ q)
    (t : (SSet.stdSimplex.{0}.obj b).obj (secondEntry.obj q)) :
    cornerEquiv a b q' (x ≫ u, (SSet.stdSimplex.{0}.obj b).map (secondEntry.map u) t) =
      cornerEquiv a b q (x, t) ≫ u := by
  refine Quiver.Hom.unop_inj (funext fun i ↦ ?_)
  fin_cases i <;> rfl

/-- The chains into an ordinal along the second entry, times a corepresented diagram without
steps there, are corepresented. -/
def cornerTimesIso (a b : SimplexCategory) :
    Canon.mapSpace.corep (op (pairIndex a ⦋0⦌)) ⊗
        (secondEntry ⋙ discreteSpace (SSet.stdSimplex.{0}.obj b)) ≅
      Canon.mapSpace.corep (op (pairIndex a b)) :=
  NatIso.ofComponents
    (fun q ↦ NatIso.ofComponents (fun _ ↦ (cornerEquiv a b q).toIso) fun _ ↦ rfl)
    fun u ↦ by
      ext l z
      exact cornerEquiv_naturality a b u _ _

/-- A product with the chains into the interval along the second entry, times a corepresented
diagram without steps there, is a product of the chains with a corepresented diagram. -/
def cornerChainsIso (a b : SimplexCategory) :
    Canon.mapSpace.corep (op (pairIndex a ⦋0⦌)) ⊗
        (secondEntry ⋙ discreteSpace ((Δ[1] : SSet.{0}) ⊗ SSet.stdSimplex.{0}.obj b)) ≅
      chainsInto ⊗ Canon.mapSpace.corep (op (pairIndex a b)) :=
  NatIso.ofComponents (fun q ↦ NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun z ↦ (SSet.stdSimplex.objEquiv z.2.1, cornerEquiv a b q (z.1, z.2.2))
      invFun := fun z ↦ (((cornerEquiv a b q).symm z.2).1,
        (SSet.stdSimplex.objEquiv.symm z.1, ((cornerEquiv a b q).symm z.2).2))
      left_inv := fun z ↦ by
        have h := (cornerEquiv a b q).symm_apply_apply (z.1, z.2.2)
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · exact (congrArg Prod.fst h :)
        · exact Equiv.symm_apply_apply _ _
        · exact (congrArg Prod.snd h :)
      right_inv := fun z ↦ Prod.ext (Equiv.apply_symm_apply _ _)
        ((cornerEquiv a b q).apply_symm_apply z.2) }) fun _ ↦ rfl)
    fun u ↦ by
      ext l z
      exact Prod.ext rfl (cornerEquiv_naturality a b u _ _)

/-- The inclusion of a vertex of the interval is anodyne. -/
theorem anodyneExtensions_vertex (e : Fin 2) :
    SSet.anodyneExtensions (SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)) := by
  have : Mono (SimplexCategory.const ⦋0⦌ ⦋1⦌ e) :=
    SimplexCategory.mono_iff_injective.2 fun i j _ ↦ Subsingleton.elim (α := Fin 1) i j
  have := Canon.mono_stdSimplexMap.{u} (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)
  let p := SSet.stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)
  have hr : SSet.Subcomplex.range p = (Λ[1, e] : (Δ[1] : SSet.{u}).Subcomplex) := by
    rw [Canon.SimplicialSpace.range_stdSimplexMap, SSet.horn_eq_iSup]
    fin_cases e
    · refine le_antisymm (le_iSup_of_le ⟨1, by simp⟩ (le_of_eq ?_)) (iSup_le fun j ↦ le_of_eq ?_)
      · rfl
      · obtain ⟨j, hj⟩ := j
        fin_cases j
        · exact absurd rfl hj
        · rfl
    · refine le_antisymm (le_iSup_of_le ⟨0, by simp⟩ (le_of_eq ?_)) (iSup_le fun j ↦ le_of_eq ?_)
      · rfl
      · obtain ⟨j, hj⟩ := j
        fin_cases j
        · rfl
        · exact absurd rfl hj
  have h : SSet.anodyneExtensions (SSet.Subcomplex.range p).ι :=
    hr ▸ SSet.anodyneExtensions.horn_ι e
  have h' := MorphismProperty.comp_mem _ (SSet.Subcomplex.toRange p) _
    (SSet.anodyneExtensions.of_isIso _) h
  rwa [SSet.Subcomplex.toRange_ι] at h'

variable {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (hY : IsInjectivelyFibrant Y)
  (hc : ∀ {q q'} (u : q ⟶ q'), IsWeakEquivalence (Y.map u))

include hc

/-- Restriction along a vertex of a simplex in the second direction is a weak equivalence. -/
theorem isWeakEquivalence_precomp_vertex (a : SimplexCategory) (b : ℕ) (v : Fin (b + 1)) :
    IsWeakEquivalence (mapSpace.precomp (Canon.mapSpace.corep (op (pairIndex a ⦋0⦌)) ◁
      alongSecond (SSet.stdSimplex.{0}.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ v))) Y) := by
  let g : pairIndex a ⦋0⦌ ⟶ pairIndex a ⦋b⦌ :=
    Codiagonal.pairHom (𝟙 a) (SimplexCategory.const ⦋0⦌ ⦋b⦌ v)
  have e : (cornerTimesIso a ⦋0⦌).inv ≫ (Canon.mapSpace.corep (op (pairIndex a ⦋0⦌)) ◁
      alongSecond (SSet.stdSimplex.{0}.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ v))) ≫
        (cornerTimesIso a ⦋b⦌).hom = Canon.mapSpace.corepMap g.op := by
    ext q l x
    refine Quiver.Hom.unop_inj (funext fun i ↦ ?_)
    fin_cases i
    · exact (Category.comp_id _).symm
    · rfl
  have h : IsWeakEquivalence (mapSpace.precomp (Canon.mapSpace.corepMap g.op) Y) :=
    (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso
      (Canon.mapSpace.evalCorep _ Y).hom)).1 (by
        rw [Canon.mapSpace.precomp_corepMap]
        exact (IsWeakEquivalence.of_isIso _).comp (hc g.op))
  rw [← e, Canon.mapSpace.precomp_comp, Canon.mapSpace.precomp_comp] at h
  have hi : ∀ {P Q : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (i : P ≅ Q),
      IsWeakEquivalence (mapSpace.precomp i.hom Y) := fun i ↦ by
    have : IsIso (mapSpace.precomp i.hom Y) := ⟨mapSpace.precomp i.inv Y,
      by rw [← Canon.mapSpace.precomp_comp, Iso.inv_hom_id, Canon.mapSpace.precomp_id],
      by rw [← Canon.mapSpace.precomp_comp, Iso.hom_inv_id, Canon.mapSpace.precomp_id]⟩
    exact IsWeakEquivalence.of_isIso _
  exact (IsWeakEquivalence.comp_iff_right (hi (cornerTimesIso a ⦋b⦌))).1
    ((IsWeakEquivalence.comp_iff_left (hi (cornerTimesIso a ⦋0⦌).symm)).1
      (by simpa only [Category.assoc, Iso.symm_hom] using h))

include hY

attribute [local instance] Functor.functorCategoryMonoidalClosed

/-- Restriction along an anodyne extension in the second direction, times a corepresented diagram,
is a weak equivalence. -/
theorem isWeakEquivalence_precomp_alongSecond {K L : SSet.{0}} {c : K ⟶ L}
    (hk : SSet.anodyneExtensions c) (a : SimplexCategory) :
    IsWeakEquivalence (mapSpace.precomp
      (Canon.mapSpace.corep (op (pairIndex a ⦋0⦌)) ◁ alongSecond c) Y) := by
  let W := Canon.mapSpace.corep (op (pairIndex a ⦋0⦌))
  let E := Canon.diagramExp W Y
  let adj := secondEntry.ranAdjunction SSet.{0}
  have hX := (Canon.isInjectivelyFibrant_diagramExp W hY).of_adjunction adj
  have hF : Canon.SimplicialSpace.IsDiscretelyFibrant (secondEntry.ran.obj E) := fun _ _ d hd ↦
    have := hd
    have := Canon.mono_discreteSpaceMap d
    Canon.mapSpace.fibration_precomp _ hX
  have key : ∀ {K L : SSet.{0}} (d : K ⟶ L),
      IsWeakEquivalence (mapSpace.precomp (discreteSpaceMap d) (secondEntry.ran.obj E)) ↔
        IsWeakEquivalence (mapSpace.precomp (W ◁ alongSecond d) Y) := fun {K L} d ↦ by
    have e : mapSpace.precomp (discreteSpaceMap d) (secondEntry.ran.obj E) ≫
        (Canon.mapSpace.adjointIso adj (discreteSpace K) E).hom =
          (Canon.mapSpace.adjointIso adj (discreteSpace L) E).hom ≫
            mapSpace.precomp (alongSecond d) E :=
      SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
        adj.homEquiv_naturality_left_symm _ φ
    rw [← Canon.mapSpace.isWeakEquivalence_precomp_diagramExp_iff,
      ← IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso
        (Canon.mapSpace.adjointIso adj (discreteSpace K) E).hom), e,
      IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso _)]
  have := Canon.mono_of_anodyneExtensions hk
  exact (key c).1 ((hF.restrictionEquivalences_iff c).1 (restrictionEquivalences_of_anodyne hF
    (fun b v ↦ (key _).2 (isWeakEquivalence_precomp_vertex hc a b v)) hk))

/-- **Chains are invisible to an essentially constant target**: maps out of the products with the
chains into a fibrant diagram whose maps are weak equivalences are maps out of either end. -/
theorem isWeakEquivalence_precomp_atChain (A : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
    (e : Fin 2) : IsWeakEquivalence (mapSpace.precomp (atChain e A) Y) := by
  let m := constantChain e (𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}))
  have hm : ∀ q, IsWeakEquivalence (mapSpace.precomp (m ▷ Canon.mapSpace.uliftCorep q) Y) :=
    fun q ↦ by
    rw [Canon.mapSpace.isWeakEquivalence_precomp_whiskerRight_corep_iff]
    obtain ⟨p⟩ := q
    obtain ⟨a, b, rfl⟩ : ∃ a b, p = pairIndex a b :=
      ⟨p 0, p 1, funext fun i ↦ by fin_cases i <;> rfl⟩
    let c : SSet.stdSimplex.{0}.obj b ⟶ (Δ[1] : SSet.{0}) ⊗ SSet.stdSimplex.{0}.obj b :=
      CartesianMonoidalCategory.lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
        SSet.stdSimplex.{0}.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e) ▷ _
    have : IsIso (CartesianMonoidalCategory.lift (SSet.stdSimplex.isTerminalObj₀.from
        (SSet.stdSimplex.{0}.obj b)) (𝟙 (SSet.stdSimplex.{0}.obj b))) :=
      ⟨CartesianMonoidalCategory.snd _ _, CartesianMonoidalCategory.lift_snd _ _,
        CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
          (by simp)⟩
    have hc' : SSet.anodyneExtensions c :=
      MorphismProperty.comp_mem _ _ _ (SSet.anodyneExtensions.of_isIso _)
        ((anodyneExtensions_vertex e).whiskerRight _)
    have h := isWeakEquivalence_precomp_alongSecond hY hc hc' a
    have e₁ : m ▷ Canon.mapSpace.corep (op (pairIndex a b)) =
        ((λ_ _).hom ≫ (cornerTimesIso a b).inv) ≫
          (Canon.mapSpace.corep (op (pairIndex a ⦋0⦌)) ◁ alongSecond c) ≫
            (cornerChainsIso a b).hom := by
      ext r l z
      · rfl
      · exact ((cornerEquiv a b r).apply_symm_apply z.2).symm
    rw [e₁, Canon.mapSpace.precomp_comp, Canon.mapSpace.precomp_comp]
    have hi : ∀ {P Q : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (i : P ⟶ Q) [IsIso i],
        IsWeakEquivalence (mapSpace.precomp i Y) := fun i _ ↦ by
      have : IsIso (mapSpace.precomp i Y) := ⟨mapSpace.precomp (inv i) Y,
        by rw [← Canon.mapSpace.precomp_comp, IsIso.inv_hom_id, Canon.mapSpace.precomp_id],
        by rw [← Canon.mapSpace.precomp_comp, IsIso.hom_inv_id, Canon.mapSpace.precomp_id]⟩
      exact IsWeakEquivalence.of_isIso _
    exact ((hi _).comp h).comp (hi _)
  have h := Canon.mapSpace.isWeakEquivalence_precomp_whiskerRight hY hm A
  have e' : atChain e A = (λ_ A).inv ≫ m ▷ A := by
    refine NatTrans.ext (funext fun q ↦ ?_)
    ext l x
    rfl
  rw [e', Canon.mapSpace.precomp_comp]
  have : IsIso (mapSpace.precomp (λ_ A).inv Y) := ⟨mapSpace.precomp (λ_ A).hom Y,
    by rw [← Canon.mapSpace.precomp_comp, Iso.hom_inv_id, Canon.mapSpace.precomp_id],
    by rw [← Canon.mapSpace.precomp_comp, Iso.inv_hom_id, Canon.mapSpace.precomp_id]⟩
  exact h.comp (IsWeakEquivalence.of_isIso _)

end FusionFieldTheory.CosliceTwo

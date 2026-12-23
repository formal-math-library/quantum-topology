import Canon.Bridge.Proofs.Braid.Closure
import Canon.Bridge.Proofs.ReshetikhinTuraev.EndScalar
import Canon.Bridge.Proofs.ReshetikhinTuraev.LineTrace
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.ReshetikhinTuraev.CutTrace
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Other.Proofs.Lemmas.Braid.Closure.Realisation
import Canon.Other.Proofs.Lemmas.Braid.Closure.Rotated
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Conjugation
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedClosure
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ClosedWord
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.ColourInvariance
import Canon.ReshetikhinTuraev.Invariant

/-!
# Kirby sums of closed braids and colouring sums of sliced diagrams

The sum `ReshetikhinTuraev.braidClosureValue.kirbySum` of a braid word is the colouring sum of
every sliced diagram of a framed link that is a closure of the braid of that word. The diagram
that is evaluated is the closure of the word turned by a half turn; it draws the same framed link
with all components reversed, and its value is the trace of the action of the word on a line of
colours, which sits in the tensor power of the direct sum as a cut.
-/

noncomputable section

universe w v u

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits
open Canon (tensorList endObject TangleEnd)
open Canon.BraidLine (act cross top lineMap)
open Canon.SlicedTangle (swapAt)
open Canon.CableFormula (natLetters)
open Canon.BraidWord (upEnds)

/-- The permutation of a word turned by a half turn: the inverse permutation, conjugated by the
reflection of the places. -/
theorem toPerm_ofWord_halfTurn {n : ℕ} : ∀ w : Canon.BraidWord n,
    Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord
        (w.reverse.map (Prod.map Fin.rev _root_.id) : Canon.BraidWord n)) =
      Fin.revPerm * (Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w))⁻¹ * Fin.revPerm
  | [] => by ext; simp
  | (i, o) :: w => by
    have hl : Canon.BraidGroup.left (Fin.rev i) = Fin.revPerm (Canon.BraidGroup.right i) := by
      have := i.isLt
      ext
      simp [Canon.BraidGroup.left, Canon.BraidGroup.right, Fin.val_rev]
      omega
    have hr : Canon.BraidGroup.right (Fin.rev i) = Fin.revPerm (Canon.BraidGroup.left i) := by
      have := i.isLt
      ext
      simp [Canon.BraidGroup.left, Canon.BraidGroup.right, Fin.val_rev]
      omega
    rw [List.reverse_cons, List.map_append, List.map_singleton]
    cases o <;>
    · simp only [Canon.BraidGroup.ofWord_append, Canon.BraidGroup.ofWord_cons,
        Canon.BraidGroup.ofWord_nil, map_mul, mul_one, Prod.map_apply, cond_true, cond_false,
        map_inv, Canon.BraidGroup.toPerm_σ, toPerm_ofWord_halfTurn w, hl, hr, Equiv.swap_inv,
        id_eq, mul_inv_rev]
      rw [Equiv.swap_apply_apply, Equiv.swap_comm]
      ext p
      simp

/-- The closure diagram of a word represents every framed closure of the braid of the word. -/
theorem representsFramed_closureDiagram_of_isFramedClosure {n : ℕ} {w : Canon.BraidWord n}
    {F : Canon.SpatialFramedLink} (h : (Canon.BraidGroup.ofWord w).IsFramedClosure F)
    (hn : 0 < n) : w.closureDiagram.RepresentsFramed F := by
  obtain ⟨_, M, -, hM⟩ := Canon.BraidWord.exists_represents_closureDiagram w hn
  exact ⟨M, hM, Canon.BraidGroup.IsFramedClosure.isIsotopic
    ⟨w, rfl, M, hM, Canon.SpatialFramedLink.isIsotopic_refl _⟩ h⟩

/-- A map of the positions that is constant exactly on the cycles of a word and reaches every
number matches the components of the closure of the word with the numbers. -/
theorem exists_componentEquiv {n N : ℕ} (w : List (Fin (n - 1) × Bool)) (c : Fin n → Fin N)
    (hc : Function.Surjective c)
    (h : ∀ p q, c p = c q ↔ (Braid.strandPerm w).SameCycle p q) :
    ∃ Ψ : Component w ≃ Fin N, ∀ p, Ψ (Component.mk w p) = c p := by
  refine ⟨Equiv.ofBijective (Quotient.lift c fun p q hpq => (h p q).2 hpq) ⟨?_, ?_⟩, fun p => rfl⟩
  · exact fun x y => Quotient.inductionOn₂ x y fun p q hpq => Quotient.sound ((h p q).1 hpq)
  · exact fun i => (hc i).elim fun p hp => ⟨Quotient.mk _ p, hp⟩

/-- The components of a framed closure of the braid of a word are as many as the cycles of the
word. -/
theorem card_component_eq_numComponents {n : ℕ} (w : List (Fin (n - 1) × Bool))
    {F : Canon.SpatialFramedLink}
    (hF : Canon.BraidGroup.IsFramedClosure (Canon.BraidGroup.ofWord w) F) :
    Fintype.card (Component w) = F.numComponents := by
  obtain ⟨f, hl⟩ := Canon.BraidGroup.isFramedClosure_iff_exists_isLabelledClosure.1 hF
  obtain ⟨Ψ, -⟩ := exists_componentEquiv w f hl.surjective fun p q => by
    rw [← Braid.track_perm_eq_strandPerm, Canon.BraidWord.track, Equiv.Perm.sameCycle_inv,
        hl.apply_eq_iff]
  exact (Fintype.card_congr Ψ).trans (Fintype.card_fin _)

end ReshetikhinTuraev

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits
open Canon (BraidWord)
open Canon.SlicedTangle (NoCoupon noCouponMap)
open Canon.BraidGroup (ofWord IsFramedClosure toPerm)

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Finite (Canon.SimpleClass C)]
  [Canon.IsFusionCategory k C]

/-- The Kirby sum of a word is the colouring sum of every sliced diagram, labelled by components,
of a framed link that is a closure of its braid. -/
theorem kirbySum_eq_colouringSum (θ : 𝟭 C ≅ 𝟭 C)
    (htr : ∀ {X : C} (f : X ⟶ X), Canon.catTrace f = TensorCat.ribbonTrace θ f)
    {I : Type*} [Fintype I] (V : I → C) [HasBiproduct V] (σ : I ≃ Canon.SimpleClass C)
    (hV : ∀ i, Nonempty (V i ≅ (σ i).rep)) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    {F : Canon.SpatialFramedLink} (hF : IsFramedClosure (ofWord w) F) {m : ℕ}
    (d : Canon.SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []) (hd : d.IsComponentLabelled)
    (h : d.linkDiagram.RepresentsFramed F) :
    braidClosureValue.kirbySum k θ V w = Canon.colouringSum k C d hd := by
  classical
  rcases n with _ | n
  · obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun a _ => by
      have := a.1.isLt
      omega
    obtain ⟨v, -, hv⟩ := hF
    obtain rfl : v = [] := List.eq_nil_iff_forall_not_mem.2 fun a _ => by
      have := a.1.isLt
      omega
    let e : Canon.SlicedTangle (Fin 0) (NoCoupon (Fin 0)) [] [] := ⟨[], rfl⟩
    have he : e.IsComponentLabelled := ⟨by decide, fun i => i.elim0⟩
    have hiso : (Canon.BraidWord.closureDiagram ([] : BraidWord 0)).IsIso e.linkDiagram :=
      ⟨rfl, Equiv.refl _, fun x => x.elim0, fun x => x.1.elim0⟩
    rw [Canon.colouringSum_eq_of_representsFramed k C hd he h (hv.of_isIso hiso),
      Canon.colouringSum]
    have hI : IsEmpty (Component ([] : List (Fin (0 - 1) × Bool))) :=
      ⟨fun x => Quotient.inductionOn x fun p => p.elim0⟩
    rw [braidClosureValue.kirbySum, Fintype.sum_unique, Fintype.sum_unique, Finset.univ_eq_empty,
      Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_empty, one_mul, one_mul,
      braidClosureValue.colouredTrace, ← htr, endScalar_eq_other]
    refine congrArg (Canon.endScalar k) ?_
    have h1 : FreeGroup.mk ([] : List (Fin (0 - 1) × Bool)) = 1 := rfl
    rw [h1, map_one, map_one]
    show Canon.catTrace (𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C)
    rw [Category.comp_id]
    exact (Canon.catTrace_id _).trans Canon.catDim_unit
  set v : BraidWord (n + 1) := w.reverse.map (Prod.map Fin.rev _root_.id) with hv
  have hw := representsFramed_closureDiagram_of_isFramedClosure hF n.succ_pos
  obtain ⟨f, hl⟩ := Canon.BraidGroup.isFramedClosure_iff_exists_isLabelledClosure.1
    (⟨v, rfl, Canon.BraidWord.representsFramed_closureDiagram_turned hw⟩ :
      IsFramedClosure (ofWord v) (F.reverseComponents fun _ => true))
  obtain ⟨u, hu, hc, hnum⟩ := hl.exists_isNumberedDiagram
  rw [Canon.colouringSum_eq_of_isIsotopicUnoriented k C hd hnum.isComponentLabelled
    ⟨fun _ => true, Canon.SpatialFramedLink.isIsotopic_refl _⟩ h hnum.representsFramed]
  set c := f ∘ Fin.rev with hcdef
  set u' : BraidWord (n + 1) := u.map (Prod.map Fin.rev _root_.id) with hu'
  have htop : Canon.BraidLine.top (Canon.BraidWord.upEnds c) (Canon.CableFormula.natLetters u') =
      Canon.BraidWord.upEnds c :=
    (Canon.BraidLine.top_natLetters u' c).trans (congrArg _ hc)
  obtain ⟨Ψ, hΨ⟩ := exists_componentEquiv w c (hl.surjective.comp Fin.rev_surjective) fun p q => by
    have hrev : (Fin.revPerm (n := n + 1))⁻¹ = Fin.revPerm := rfl
    have hconj := Equiv.Perm.sameCycle_conj (f := (toPerm (ofWord w))⁻¹)
      (g := (Fin.revPerm : Equiv.Perm (Fin (n + 1)))) (x := p.rev) (y := q.rev)
    rw [hrev] at hconj
    rw [hcdef, Function.comp_apply, Function.comp_apply, hl.apply_eq_iff, hv,
      toPerm_ofWord_halfTurn, hconj, ← Braid.track_perm_eq_strandPerm,
          Canon.BraidWord.track]
    simp
  have hrep : ∀ X : C, BraidRep.rep X (n + 1)
      (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk u'.reverse)) =
      BraidRep.rep X (n + 1) (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)) := by
    intro X
    obtain ⟨ψ, hψ⟩ := exists_turnedRep X n
    have hwv : v.map (Prod.map Fin.rev _root_.id) = w.reverse := by
      rw [hv, List.map_map]
      conv_rhs => rw [← List.map_id w.reverse]
      exact List.map_congr_left fun a _ => by simp [Prod.map]
    refine MulOpposite.op_injective ?_
    rw [← hψ u, hu, hψ v, hwv, List.reverse_reverse]
  rw [braidClosureValue.kirbySum, Canon.colouringSum]
  refine Fintype.sum_equiv (Ψ.arrowCongr σ) _ _ fun col => ?_
  set g := Ψ.arrowCongr σ col with hg
  have hgc : ∀ x, g (Ψ x) = σ (col x) := fun x => by simp [hg]
  refine congrArg₂ (· * ·) (Fintype.prod_equiv Ψ _ _ fun x => ?_) ?_
  · rw [hgc x, ← Canon.qdim_congr (hV (col x)).some, TensorCat.ribbonScalarDim,
      TensorCat.ribbonDim, ← htr, endScalar_eq_other]
    exact congrArg (fun f => Canon.endScalar k (Canon.leftQuantumTrace f)) (Category.id_comp _)
  · let j : Fin _ → I := fun a => col (Ψ.symm a)
    have hj : ∀ a, (σ (j a)).rep = (g a).rep := fun a => by
      rw [← hgc, Equiv.apply_symm_apply]
    let e : ∀ a, V (j a) ≅ (g a).rep := fun a => (hV (j a)).some ≪≫ eqToIso (hj a)
    rw [Canon.BraidLine.eval_closeUp_cutClosure _ c u' hc, htr,
      ribbonTrace_act_upEnds θ _ (⨁ V) (fun a => (e a).inv ≫ biproduct.ι V (j a))
        (fun a => biproduct.π V (j a) ≫ (e a).hom) (fun a => by simp) c u' htop,
      hrep, endScalar_eq_other, braidClosureValue.colouredTrace]
    refine congrArg (fun z => Canon.endScalar k (TensorCat.ribbonTrace θ (z ≫ _))) ?_
    refine congrArg (braidClosureValue.tensorPowMap (n + 1)) (funext fun a => ?_)
    have hja : j (c a) = col (Component.mk w a) := by simp [j, ← hΨ]
    rw [← hja]
    simp

end ReshetikhinTuraev

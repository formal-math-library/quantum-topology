import Canon.Bridge.Proofs.ReshetikhinTuraev.Surgery
import Canon.Bridge.Proofs.SpinModular.Link.GradedValue
import Canon.Other.Proofs.Category.Fusion.GrothendieckRing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ClosedWord.Mirror
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.ClosureEvaluation

/-!
# Coloured traces of braid words as values of labelled closures

The trace of a word in the tensor power of a direct sum, cut down to given colours, is the value
of the labelled closure of the word in the dual colours: the representation composes the letters
against the orientation of the strands.

## Main results

* `Canon.SpinModular.colouredTrace_eq_value`
* `Canon.SpinModular.sum_colouredTrace_eq_weightedValue`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Function
open scoped Manifold ContDiff

namespace Canon.SpinModular

open BraidWord CableFormula BraidLine SlicedTangle

universe w v u

section Braid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Words with the same braid act alike on tensor powers. -/
theorem rep_mk_eq_of_ofWord_eq (X : C) {n : ℕ} {u w : BraidWord (n + 1)}
    (h : BraidGroup.ofWord u = BraidGroup.ofWord w) :
    BraidRep.rep X (n + 1) (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk u)) =
      BraidRep.rep X (n + 1) (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)) := by
  let ψ : BraidGroup (n + 1) →* Aut (BraidRep.tensorPow X (n + 1)) :=
    BraidGroup.lift (fun i => BraidRep.gen X n i)
      (fun i j h => BraidRep.gen_comm X n i j (by omega))
      (fun i j h => BraidRep.gen_braid X n i j (by omega))
  have hψ : ∀ v : BraidWord (n + 1), ψ (BraidGroup.ofWord v) =
      BraidRep.rep X (n + 1) (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk v)) := by
    intro v
    induction v with
    | nil =>
      have h1 : FreeGroup.mk ([] : List (Fin (n + 1 - 1) × Bool)) = 1 := rfl
      rw [BraidGroup.ofWord_nil, h1, map_one, map_one, map_one]
    | cons a v ih =>
      obtain ⟨i, o⟩ := a
      rw [BraidGroup.ofWord_cons, map_mul, ih,
        show FreeGroup.mk ((i, o) :: v : List (Fin (n + 1 - 1) × Bool)) =
          FreeGroup.mk [(i, o)] * FreeGroup.mk v from
          (FreeGroup.mul_mk (L₁ := [(i, o)]) (L₂ := v)).symm, map_mul, map_mul]
      congr 1
      cases o
      · show ψ (BraidGroup.σ i)⁻¹ = _
        have e : Braid.BraidGroup.mk (n + 1) (FreeGroup.mk [(i, false)]) =
            (Braid.BraidGroup.σ (n := n + 1) i)⁻¹ :=
          map_inv (Braid.BraidGroup.mk (n + 1)) (FreeGroup.of i)
        rw [e, map_inv, map_inv]
        refine congrArg _ ?_
        exact (BraidGroup.lift_σ _ _ _ i).trans (BraidRep.rep_σ X n i).symm
      · show ψ (BraidGroup.σ i) = _
        exact (BraidGroup.lift_σ _ _ _ i).trans (BraidRep.rep_σ X n i).symm
  rw [← hψ u, ← hψ w, h]

end Braid

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]
  {θ : 𝟭 C ≅ 𝟭 C} {I : Type*} [Fintype I] {V : I → C} [HasBiproduct V]

omit [IsFusionCategory k C] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
  [Fintype (SimpleClass C)] [Fintype I] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The coloured trace of a word is the value of every labelled closure of it in colours whose
duals are those of the word. -/
theorem colouredTrace_eq_value [HasScalarEnd_o k (𝟙_ C)]
    (htr : ∀ {X : C} (f : X ⟶ X), catTrace f = TensorCat.ribbonTrace θ f) {n : ℕ}
    {w : List (Fin (n + 1 - 1) × Bool)} {F : SpatialFramedLink}
    {g : Fin (n + 1) → Fin F.numComponents}
    (hF : BraidGroup.IsLabelledClosure (BraidGroup.ofWord w) F g)
    (col : ReshetikhinTuraev.Component w → I) (Y : Fin F.numComponents → C)
    (hY : ∀ p, Nonempty (((Y (g p))ᘁ : C) ≅ V (col (ReshetikhinTuraev.Component.mk w p)))) :
    TensorCat.endScalar k (ReshetikhinTuraev.braidClosureValue.colouredTrace θ V w col) =
      RibbonValue.value k (RibbonValue.withLoops (RibbonValue.emptyGraph C) F.toFramedLink Y
        (RibbonValue.disjoint_emptyGraph _)) := by
  classical
  obtain ⟨u, hu, hc, hd⟩ := hF.exists_isNumberedDiagram
  rw [RibbonValue.value_loops_eq_eval F hd Y, eval_closeUp_cutClosure_ofFn,
    ReshetikhinTuraev.braidClosureValue.colouredTrace, ReshetikhinTuraev.endScalar_eq_other]
  refine congrArg (endScalar k) ?_
  have hcongr : ∀ {α : Type} (f : α → C) {L L' : List α}
      {v v' : List (ℕ × Bool)} (_ : L = L') (_ : v = v') (e : top L v = L) (e' : top L' v' = L'),
      catTrace (act f L v ≫ eqToHom (congrArg (tensorList f) e)) =
        catTrace (act f L' v' ≫ eqToHom (congrArg (tensorList f) e')) := by
    intro α f L L' v v' hL hv e e'
    subst hL hv
    rfl
  set c := g ∘ Fin.rev with hcdef
  set u' : BraidWord (n + 1) := u.map (Prod.map Fin.rev _root_.id) with hu'
  have htop : top (List.ofFn g) (natLetters u.reverse) = List.ofFn g :=
    top_natLetters_reverse_eq hc
  have hupc : top (upEnds c) (natLetters u') = upEnds c :=
    (top_natLetters u' c).trans (congrArg upEnds hc)
  have hlen : (upEnds c).length = n + 1 := by rw [upEnds_eq_ofFn, List.length_ofFn]
  have hlt : ∀ x ∈ natLetters u', x.1 + 1 < (upEnds c).length := fun x hx => by
    have := add_two_le_of_mem_natLetters hx
    omega
  have hrev : c ∘ Fin.rev = g := funext fun p => by simp [c]
  have hdown : top ((List.ofFn g).map fun j => (j, false)) (natLetters u.reverse) =
      (List.ofFn g).map fun j => (j, false) := by rw [top_map, htop]
  have hdual : top (dualEnds (upEnds c)) (mirrorLetters (upEnds c).length (natLetters u')) =
      dualEnds (upEnds c) := by
    rw [hlen, mirrorLetters_natLetters_map_rev, dualEnds_upEnds, hrev, hdown]
  have hcl : top (List.ofFn c) (natLetters u') = List.ofFn c :=
    (top_ofFn_natLetters c u').trans (congrArg List.ofFn hc)
  have hcl' : top ((List.ofFn c).map fun j => (j, true)) (natLetters u') =
      (List.ofFn c).map fun j => (j, true) := by rw [top_map, hcl]
  let Y' : Fin F.numComponents → C := fun j => (Y j)ᘁ
  have hupg : top (upEnds g) (natLetters u.reverse) = upEnds g := by
    rw [upEnds_eq_map, top_map, htop]
  have hupg' : top ((List.ofFn g).map fun j => (j, true)) (natLetters u.reverse) =
      (List.ofFn g).map fun j => (j, true) := by rw [top_map, htop]
  symm
  calc
    _ = catTrace (act (endObject Y) (upEnds c) (natLetters u') ≫
        eqToHom (congrArg (endsObject Y) hupc)) :=
      (catTrace_act_relabel (endObject Y) (fun j => (j, true)) hcl hcl').symm.trans
        (hcongr _ (upEnds_eq_map c).symm rfl hcl' hupc)
    _ = catTrace (act (endObject Y) ((List.ofFn g).map fun j => (j, false))
          (natLetters u.reverse) ≫ eqToHom (congrArg (endsObject Y) hdown)) := by
      refine (catTrace_act_mirror Y _ _ hlt hupc hdual).symm.trans (hcongr _ ?_ ?_ hdual hdown)
      · rw [dualEnds_upEnds, hrev]
      · rw [hlen, mirrorLetters_natLetters_map_rev]
    _ = catTrace (act (endObject Y') (upEnds g) (natLetters u.reverse) ≫
        eqToHom (congrArg (endsObject Y') hupg)) :=
      (catTrace_act_relabel (endObject Y) (fun j => (j, false)) htop hdown).trans
        ((catTrace_act_relabel (endObject Y') (fun j => (j, true)) htop hupg').symm.trans
          (hcongr _ (upEnds_eq_map g).symm rfl hupg' hupg))
    _ = _ := by
      have hsurj : Surjective g := hF.surjective
      choose s hs using hsurj
      have hcomp : ∀ p, ReshetikhinTuraev.Component.mk w (s (g p)) =
          ReshetikhinTuraev.Component.mk w p := fun p => Quotient.sound (by
        show (Braid.strandPerm w).SameCycle _ _
        rw [← Braid.track_perm_eq_strandPerm, BraidWord.track, Equiv.Perm.sameCycle_inv,
          ← hF.apply_eq_iff, hs])
      let j : Fin F.numComponents → I := fun a => col (ReshetikhinTuraev.Component.mk w (s a))
      let e : ∀ a, V (j a) ≅ Y' a := fun a =>
        ((hY (s a)).some ≪≫ eqToIso rfl).symm ≪≫ eqToIso (by rw [hs])
      rw [htr, ReshetikhinTuraev.ribbonTrace_act_upEnds θ Y' (⨁ V)
        (fun a => (e a).inv ≫ biproduct.ι V (j a)) (fun a => biproduct.π V (j a) ≫ (e a).hom)
        (fun a => by simp) g u.reverse hupg, List.reverse_reverse, rep_mk_eq_of_ofWord_eq _ hu]
      refine congrArg (fun z => TensorCat.ribbonTrace θ (z ≫ _)) ?_
      refine congrArg (ReshetikhinTuraev.braidClosureValue.tensorPowMap (n + 1))
        (funext fun a => ?_)
      have hja : j (g a) = col (ReshetikhinTuraev.Component.mk w a) := congrArg col (hcomp a)
      rw [← hja]
      simp

omit [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] in
/-- **The weighted sum of coloured traces is the weighted value of the labelled closure**, the
colours of the closure being the duals. -/
theorem sum_colouredTrace_eq_weightedValue [IsAlgClosed k]
    (htr : ∀ {X : C} (f : X ⟶ X), catTrace f = TensorCat.ribbonTrace θ f)
    (σ : I ≃ SimpleClass C) (hV : ∀ i, Nonempty (V i ≅ (σ i).rep)) {n : ℕ}
    {w : List (Fin (n + 1 - 1) × Bool)} {F : SpatialFramedLink}
    {g : Fin (n + 1) → Fin F.numComponents}
    (hF : BraidGroup.IsLabelledClosure (BraidGroup.ofWord w) F g)
    (Φ : ReshetikhinTuraev.Component w ≃ Fin F.numComponents)
    (hΦ : ∀ p, Φ (ReshetikhinTuraev.Component.mk w p) = g p)
    (wt : ReshetikhinTuraev.Component w → SimpleClass C → k) :
    ∑ col : ReshetikhinTuraev.Component w → I, (∏ c, wt c (σ (col c))) *
        TensorCat.endScalar k (ReshetikhinTuraev.braidClosureValue.colouredTrace θ V w col) =
      RibbonValue.weightedValue k F (fun s : SimpleClass C => s.rep)
        fun i s => wt (Φ.symm i) (GrothendieckRing.dualClass k s) := by
  classical
  refine Eq.trans ?_
    (RibbonValue.valueWithLoops_of_disjoint (RibbonValue.disjoint_emptyGraph F.toFramedLink) _ _).symm
  let dual : SimpleClass C ≃ SimpleClass C :=
    Involutive.toPerm (GrothendieckRing.dualClass k) (GrothendieckRing.dualClass_dualClass k)
  refine Fintype.sum_equiv (Φ.arrowCongr (σ.trans dual)) _ _ fun col => ?_
  refine congrArg₂ (· * ·) (Fintype.prod_equiv Φ _ _ fun c => ?_) ?_
  · simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.trans_apply,
      Equiv.symm_apply_apply]
    exact congrArg (wt c) (GrothendieckRing.dualClass_dualClass k (σ (col c))).symm
  · refine colouredTrace_eq_value htr hF col _ fun p => ?_
    set s := σ (col (ReshetikhinTuraev.Component.mk w p))
    obtain ⟨e⟩ := (GrothendieckRing.dualClass_eq_iff k (GrothendieckRing.dualClass k s) s).1
      (GrothendieckRing.dualClass_dualClass k s)
    have hval : Φ.arrowCongr (σ.trans dual) col (g p) = GrothendieckRing.dualClass k s := by
      simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.trans_apply, ← hΦ,
        Equiv.symm_apply_apply]
      rfl
    refine ⟨?_ ≪≫ (hV (col (ReshetikhinTuraev.Component.mk w p))).some.symm⟩
    show (((Φ.arrowCongr (σ.trans dual) col (g p)).rep)ᘁ : C) ≅ _
    rw [hval]
    exact e

end Canon.SpinModular

end

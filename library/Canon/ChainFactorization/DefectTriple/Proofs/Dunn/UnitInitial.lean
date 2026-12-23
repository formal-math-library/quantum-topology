/-
Units of powers along a nerve with an initial object.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.Powers
import Canon.InfinityCat.SymmetricMonoidalCategory
import Canon.Lemmas.InfinityCat.FinalOverZero
import Canon.Lemmas.InfinityCat.KanExtension.InitialSection
import Canon.Lemmas.InfinityCat.KanExtension.TerminalCone

/-!
# Units of powers along a nerve with an initial object

Let `R : J ⥤ Fin_*` send an initial object `j₀` of `J` to the empty set.  A vertex of a fibre of
the power of `q` along `R` all of whose edges in the direction of `J` are coCartesian is the left
Kan extension of its value at `j₀`, which lies in a contractible fibre, so it is initial in its
fibre: for the envelope of the associative operad, the trivial algebra is initial (Lurie,
*Higher algebra*, Proposition 3.2.1.8).

## Main results

* `FieldTheoryResults.DefectTriple.isInitialOver_fibre_powers`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {J : Type u} [Category.{0} J] {R : J ⥤ FinPtd.{u}} {j₀ : J} {V : SSet.{u}}
  {q : V ⟶ NFin.{u}}

/-- **A vertex of a fibre of the power whose values are coCartesian in the direction of `J` is
initial in the fibre.** -/
theorem isInitialOver_fibre_powers (hq : IsSymmetricMonoidal q) (h₀ : IsInitial j₀)
    (hR : (R.obj j₀).card = 0) {m : NFin.{u} _⦋0⦌}
    (w : (fibre (powers.proj q (smashProj (nerveMap R) (𝟙 NFin.{u}))) m : SSet.{u}) _⦋0⦌)
    (hw : ∀ e : (nerve J) _⦋1⦌, IsCoCartesianEdge q
      ((powers.eval q (smashProj (nerveMap R) (𝟙 NFin.{u}))).app (op ⦋1⦌)
        (e, (powers q (smashProj (nerveMap R) (𝟙 NFin.{u}))).σ (n := 0) 0 w.1))) :
    IsInitialOver
      (terminal.from (fibre (powers.proj q (smashProj (nerveMap R) (𝟙 NFin.{u}))) m : SSet.{u}))
      w := by
  intro n σ τ _ hσ₀
  have := hq.isCoCartesianFibration.1
  let r : nerve J ⟶ NFin.{u} := nerveMap R
  let v : nerve J ⟶ NFin.{u} := lift (𝟙 _) (SSet.const m) ≫ smashProj r (𝟙 _)
  have hbase : ∀ T : SSet.{u}, smashProj r (SSet.const (X := T) m) = fst (nerve J) T ≫ v := by
    intro T
    rw [← whiskerLeft_smashProj r (SSet.const (X := T) m), ← Category.assoc]
    congr 1
  let β : nerve J ⊗ NFin.{u} ⟶ NFin.{u} := smashProj r (𝟙 _)
  let s : (∂Δ[n + 1] : SSet.{u}) ⟶ powers q β := σ ≫ (fibre (powers.proj q β) m).ι
  let P : nerve J ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ V := _ ◁ s ≫ powers.eval q β
  have hs : s ≫ powers.proj q β = SSet.const m := by
    rw [Category.assoc, fibre_ι_comp, comp_const]
  have hP : P ≫ q = fst _ _ ≫ v := by
    rw [Category.assoc, powers.eval_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, hs,
      whiskerLeft_smashProj, hbase]
  -- the values at the initial object
  let a : (nerve J) _⦋0⦌ := nerveEquiv.symm j₀
  have hv₀ : v.app _ a = NFin.pt 0 := ComposableArrows.ext₀ (congrArg FinPtd.of
    (show (R.obj j₀).card * _ = 0 by rw [hR, Nat.zero_mul]))
  let y := P.app _ (a, boundaryVertex n (Fin.last (n + 1)))
  have hy : q.app _ y = NFin.pt 0 :=
    (congrArg (fun φ ↦ φ.app _ (a, boundaryVertex n (Fin.last (n + 1)))) hP).trans hv₀
  obtain ⟨Fz, hFz, hFzq⟩ := hq.isFinalOver_of_app_eq_zero hy n
    (lift (SSet.const a) (𝟙 _) ≫ P) (SSet.const (v.app _ a)) (by
      rw [Category.assoc, hP, lift_fst_assoc, const_comp, comp_const]) rfl
  have hk : ∀ {c : J}, c = j₀ → ∀ {b : J} (g g' : c ⟶ b), g = g' := fun hc _ g g' ↦ by
    cases hc; exact h₀.hom_ext g g'
  let Y : J → Prop := fun b ↦ b = j₀
  let C : (nerve J).Subcomplex := KanExtension.chainsIn fun b : Jᵒᵖ ↦ Y b.unop
  have hC : ∀ d (z : (C : SSet.{u}).obj d),
      z.1 = (SSet.const a : (C : SSet.{u}) ⟶ nerve J).app d z := fun d z ↦ by
    have hz : ∀ i, (z.1 : ComposableArrows J d.unop.len).obj i = j₀ := z.2
    exact CategoryTheory.Functor.ext hz fun i j f ↦ hk (hz i) _ _
  obtain ⟨G, hGP, -, hGq⟩ := KanExtension.exists_extension_of_isColimitOver Y (q := q) v P
    (snd _ _ ≫ Fz) hP (by
      rw [Category.assoc, hFzq, comp_const]
      ext d ⟨z, t⟩
      refine Eq.trans ?_ (congrArg (v.app d) (hC d z)).symm
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (const_comp (X := (C : SSet.{u})) a v) d) z).symm)
    (by
      ext d ⟨z, t⟩
      change P.app d (z.1, t) = Fz.app d t.1
      rw [hC d z]
      exact (congrArg (fun φ ↦ φ.app d t) hFz).symm)
    fun b hb ↦ by
      have huniq : ∀ k : KanExtension.Below Y b, k.left.obj = j₀ := fun k ↦ k.left.property
      let k₀ : KanExtension.Below Y b := CostructuredArrow.mk (S := ObjectProperty.ι Y)
        (Y := (⟨j₀, rfl⟩ : ObjectProperty.FullSubcategory Y)) (h₀.to b)
      refine NerveCone.isColimitOver_of_subsingleton k₀
        (fun k ↦ ?_) (fun k k' ↦ ⟨fun g g' ↦ ?_⟩) ?_
      · obtain ⟨⟨c, hc⟩, f, rfl⟩ := k.mk_surjective
        obtain rfl : c = j₀ := hc
        obtain rfl : f = (show c ⟶ b from h₀.to b) := h₀.hom_ext _ _
        rfl
      · exact CostructuredArrow.hom_ext _ _
          (ObjectProperty.hom_ext _ (hk (huniq k) _ _))
      · let e := (nerveMap (KanExtension.cone Y (ComposableArrows.mk₀ b))).app (op ⦋1⦌)
          (nerve.edgeMk (Join.edge k₀ (0 : Fin 1))).edge
        refine (congrArg (IsCoCartesianEdge q) (congrArg ((powers.eval q β).app _)
          (Prod.ext (rfl : e = e) ?_))).mp (hw e)
        change _ = s.app _ ((SSet.const (boundaryVertex n 0) :
          nerve J ⟶ (∂Δ[n + 1] : SSet.{u})).app _ e)
        rw [const_app_one, σ_naturality_apply]
        exact congrArg (fun x ↦ (powers q β).σ 0 x) (congrArg Subtype.val hσ₀).symm
  obtain ⟨l, hlp, hlG⟩ := exists_powers_hom q β (SSet.const (X := Δ[n + 1]) m) G
    (by rw [hGq, whiskerLeft_smashProj, hbase])
  refine ⟨Subcomplex.lift l (range_le_fibre _ _ _ hlp), ?_, terminal.hom_ext _ _⟩
  refine (cancel_mono (fibre (powers.proj q β) m).ι).1 ?_
  rw [Category.assoc, Subcomplex.lift_ι]
  refine powers_hom_ext ?_ ?_
  · rw [Category.assoc, hlp, comp_const, ← hs]
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hlG, hGP]

end FieldTheoryResults.DefectTriple

end

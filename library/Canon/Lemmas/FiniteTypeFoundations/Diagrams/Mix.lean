import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GlueExp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Colours replaced linearly

For a matrix `M` from colours to colours, `mix M` replaces the colour `c` of every leg by the
combination of the colours `d` with coefficients `M c d`. Gluing after it is gluing before it with
the weights pulled back along `M`.

## Main definitions and results

* `DiagramSpace.mix M`: the map of algebras.
* `DiagramSpace.glueExp_mix`: it pulls the weights of a gluing back.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.GaussianParts

namespace DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C D : Type} [Fintype D]

open Classical in
/-- A graph with named legs whose leg `l` carries the combination of colours `v l`. -/
def mixAt {L : Type} [Fintype L] [DecidableEq L] (v : L → D → k) :
    Space k L →ₗ[k] DiagramSpace k D :=
  ∑ f : L → D, (∏ l, v l (f l)) • ofSpace k f

open Classical in
/-- The value as a sum over colourings. -/
theorem mixAt_apply {L : Type} [Fintype L] [DecidableEq L] (v : L → D → k) (x : Space k L) :
    mixAt v x = ∑ f : L → D, (∏ l, v l (f l)) • ofSpace k f x := by
  simp only [mixAt, LinearMap.sum_apply, LinearMap.smul_apply]

open Classical in
/-- Renamed legs carry their combinations along. -/
theorem mixAt_relabelLegs {L L' : Type} [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L']
    (e : L ≃ L') (v : L' → D → k) (x : Space k L) :
    mixAt v (Space.relabelLegs k e x) = mixAt (v ∘ e) x := by
  rw [mixAt_apply, mixAt_apply]
  refine (Fintype.sum_equiv (e.arrowCongr (Equiv.refl D)) _ _ fun f => ?_).symm
  rw [ofSpace_relabelLegs, ← Equiv.prod_comp e]
  simp only [Function.comp_apply, Equiv.arrowCongr_apply, Equiv.coe_refl, id_eq,
    Equiv.symm_apply_apply, Function.comp_def]

/-- The colour `c` of every leg replaced by the combination `M c`, as a linear map. -/
def mixHom (M : C → D → k) : DiagramSpace k C →ₗ[k] DiagramSpace k D :=
  lift (fun _ _ _ col => mixAt fun l => M (col l))
    fun _ _ _ _ _ _ e col x => mixAt_relabelLegs e (fun l => M (col l)) x

open Classical in
/-- The value on a coloured graph. -/
theorem mixHom_of (M : C → D → k) {V L : Type} [Fintype V] [Fintype L] [DecidableEq L]
    (G : Diagram V L) (col : L → C) :
    mixHom M (of k G col) = ∑ f : L → D, (∏ l, M (col l) (f l)) • of k G f := by
  rw [mixHom, lift_of, mixAt_apply]
  simp only [ofSpace_cls]

/-- The colour `c` of every leg replaced by the combination `M c` of colours, as a map of
algebras. -/
def mix (M : C → D → k) : DiagramSpace k C →ₐ[k] DiagramSpace k D :=
  AlgHom.ofLinearMap (mixHom M)
    (by
      classical
      rw [one_def, one_def, mixHom_of, Fintype.sum_unique, Fintype.prod_empty, one_smul]
      exact congrArg (of k _) (funext fun l => l.elim0))
    (fun x y => by
      classical
      have h : (mulHom k C).compr₂ (mixHom M) =
          (mulHom k D).compl₁₂ (mixHom M) (mixHom M) := by
        refine hom_ext fun n L _ _ G col => hom_ext fun m N _ _ H col' => ?_
        simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, mulHom_of_of, mixHom_of,
          map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
        rw [Finset.sum_comm, ← Fintype.sum_prod_type']
        refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow L N D) _ _ fun f => ?_
        rw [Fintype.prod_sum_type, smul_smul]
        simp only [Sum.elim_inl, Sum.elim_inr, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk]
        rw [Sum.elim_comp_inl_inr, mul_comm]
        rfl
      exact LinearMap.congr_fun (LinearMap.congr_fun h x) y)

/-- The value on a graph with named legs. -/
theorem mix_ofSpace (M : C → D → k) {L : Type} [Fintype L] [DecidableEq L] (col : L → C)
    (x : Space k L) : mix M (ofSpace k col x) = mixAt (fun l => M (col l)) x := by
  refine LinearMap.congr_fun (f := (mix M).toLinearMap.comp (ofSpace k col))
    (Space.hom_ext fun n G => ?_) x
  rw [LinearMap.comp_apply, ofSpace_of, AlgHom.toLinearMap_apply]
  change mixHom M (of k G col) = _
  rw [mixHom, lift_of, Diagram.cls_fin]

/-- The weight pulled back along a matrix. -/
def mixWeight (M : C → D → k) (w : Sym2 D → k) : Sym2 C → k :=
  Sym2.lift ⟨fun a b => ∑ p : D × D, M a p.1 * M b p.2 * w s(p.1, p.2), fun a b => by
    refine Fintype.sum_equiv (Equiv.prodComm D D) _ _ fun p => ?_
    simp [Sym2.eq_swap, mul_comm (M a p.1)]⟩

@[simp]
theorem mixWeight_mk (M : C → D → k) (w : Sym2 D → k) (a b : C) :
    mixWeight M w s(a, b) = ∑ p : D × D, M a p.1 * M b p.2 * w s(p.1, p.2) := rfl

open Classical in
/-- The colourings of the legs summed along one pairing: the pairs give the pulled-back weight. -/
theorem sum_pairWeight_mixAt {L : Type} [Fintype L] [DecidableEq L] (M : C → D → k)
    (w : Sym2 D → k) (col : L → C) (m : LegPairs L) (y : Space k {l : L // m.1 l = l}) :
    ∑ f : L → D, (∏ l, M (col l) (f l)) • (pairWeight (fun z => w (z.map f)) m.1 •
        ofSpace k (fun l : {l : L // m.1 l = l} => f l.1) y) =
      pairWeight (fun z => mixWeight M w (z.map col)) m.1 •
        mixAt (fun l : {l : L // m.1 l = l} => M (col l.1)) y := by
  let P := movedPairs m.1
  let e : {l : L // m.1 l = l} ⊕ P × Bool ≃ L :=
    (Equiv.sumCongr (Equiv.refl _) (pairEnds m)).trans (Equiv.sumCompl fun l => m.1 l = l)
  let E : (L → D) ≃ ({l : L // m.1 l = l} → D) × (P → D × D) :=
    ((e.arrowCongr (Equiv.refl D)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ D)).trans
      (Equiv.prodCongr (Equiv.refl _)
        ((Equiv.curry P Bool D).trans ((Equiv.refl P).arrowCongr (Equiv.boolArrowEquivProd D))))
  have hE : ∀ f : L → D, (E f).1 = (fun l => f l.1) ∧
      (E f).2 = fun z => (f (e (Sum.inr (z, false))), f (e (Sum.inr (z, true)))) :=
    fun f => ⟨rfl, rfl⟩
  have hz : ∀ z : P, s(e (Sum.inr (z, false)), e (Sum.inr (z, true))) = z.1 := fun z =>
    (eq_mk_out_of_mem m z.2).1
  have hsum : ∀ f : L → D, (∏ l, M (col l) (f l)) * pairWeight (fun z => w (z.map f)) m.1 =
      (∏ l : {l : L // m.1 l = l}, M (col l.1) ((E f).1 l)) *
        ∏ z : P, M (col (e (Sum.inr (z, false)))) ((E f).2 z).1 *
          M (col (e (Sum.inr (z, true)))) ((E f).2 z).2 * w s(((E f).2 z).1, ((E f).2 z).2) := by
    intro f
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type, Fintype.prod_prod_type, pairWeight,
      ← Finset.prod_coe_sort (movedPairs m.1), Finset.prod_mul_distrib, ← mul_assoc, (hE f).1, (hE f).2]
    simp only [Fintype.prod_bool]
    refine congrArg₂ (· * ·) (congrArg _ (Finset.prod_congr rfl fun z _ => mul_comm _ _))
      (Finset.prod_congr rfl fun z _ => ?_)
    rw [← Sym2.map_mk, hz]
  simp only [smul_smul, hsum]
  rw [← Equiv.sum_comp E.symm]
  have h1 : ∀ p, (fun l : {l : L // m.1 l = l} => E.symm p l.1) = p.1 := fun p =>
    (hE (E.symm p)).1.symm.trans (congrArg Prod.fst (E.apply_symm_apply p))
  simp only [Equiv.apply_symm_apply, h1]
  rw [Fintype.sum_prod_type, mixAt_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  dsimp only
  rw [← Finset.sum_smul, ← Finset.mul_sum, smul_smul,
    ← Fintype.prod_sum fun (z : P) (q : D × D) => M (col (e (Sum.inr (z, false)))) q.1 *
      M (col (e (Sum.inr (z, true)))) q.2 * w s(q.1, q.2), mul_comm, pairWeight,
    ← Finset.prod_coe_sort (movedPairs m.1)]
  refine congrArg₂ (· • ·) (congrArg (· * _) (Finset.prod_congr rfl fun z _ => ?_)) rfl
  rw [← hz z, Sym2.map_mk, mixWeight_mk]

/-- **Gluing after a linear change of colours** is gluing before it with the weights pulled
back. -/
theorem glueExp_mix (δ : k) (M : C → D → k) (w : Sym2 D → k) (x : DiagramSpace k C) :
    glueExp δ w (mix M x) = mix M (glueExp δ (mixWeight M w) x) := by
  classical
  refine LinearMap.congr_fun (f := (glueExp δ w).comp (mix M).toLinearMap)
    (g := (mix M).toLinearMap.comp (glueExp δ (mixWeight M w)))
    (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, glueExp_of]
  rw [show mix M (of k G col) = mixHom M (of k G col) from rfl, mixHom_of, map_sum]
  simp only [map_smul, glueExp_of, glueExpAt_apply, map_sum, mix_ofSpace, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ =>
    sum_pairWeight_mixAt M w col m (Space.contract k δ m.1 m.2 (G.cls k))

end DiagramSpace

end FiniteTypeFoundations

end

/-
A loop of Kirby colour traded for a coupon on a loop.
-/
import Canon.Bridge.Proofs.SpinModular.Pair.Loops
import Canon.Homfly.GraphBasis.Proofs.Closed.Reading
import Canon.Homfly.GraphBasis.Proofs.Trade.LoopCoupon
import Canon.Homfly.GraphBasis.Proofs.Trade.SimpleCoend
import Canon.Lyubashenko.Proofs.Bichrome.CubeSubstitution

/-!
# A loop of Kirby colour as a loop with a coupon

A loop of Kirby colour runs straight through the standard cube to the left of another strand.  In
a semisimple category it is one loop of a colour of which every simple object is a retract, with
the dimensions times the idempotents as a coupon, whatever other loops of Kirby colour are about.

## Main results

* `SkeinStructure.GraphBasis.kirbyValue_coupon_eq`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set
open Canon Canon.RibbonValue Canon.Skein Canon.Skein.RibbonLevel
open Canon.SlicedTangle Lyubashenko.Contraction Lyubashenko.Bichrome
open scoped Manifold ContDiff

namespace SkeinStructure.GraphBasis

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [IsModularCategory k C]
  [Fintype (Canon.SimpleClass C)] [∀ s : Canon.SimpleClass C, HasScalarEnd_o k s.rep]

/-- **A loop of Kirby colour is a loop with a coupon.** -/
theorem kirbyValue_coupon_eq {G : C} (emb : ∀ s : Canon.SimpleClass C, s.rep ⟶ G)
    (proj : ∀ s : Canon.SimpleClass C, G ⟶ s.rep)
    (hep : ∀ s, emb s ≫ proj s = 𝟙 s.rep) {p : TangleEnd C}
    {f : Box C [(G, true), p] [(G, true), p]}
    (hf : f = ∑ s, qdim k s.rep • strandBox (proj s ≫ emb s) p)
    {R RX : ClosedGraph C} {ρ : C} (hρR : ∀ i, R.1.loopColour i ≠ ρ)
    (hρX : ∀ i, RX.1.loopColour i ≠ ρ) (K L : SpatialFramedLink) (hK : K.numComponents = 1)
    (hdK : Disjoint K.toFramedLink.image R.1.image)
    (hdL : Disjoint L.toFramedLink.image (redLoops ρ R K hdK).1.image)
    (hdX : Disjoint L.toFramedLink.image RX.1.image) {δ : ℝ} (hδ : 0 < δ) {x x' : Fin 2 → ℝ}
    (hout : (RibbonPicture.ofGraph (withLoops R K.toFramedLink (fun _ => G) hdK).1
        ).restrict closedBoxᶜ = (RibbonPicture.ofGraph RX.1).restrict closedBoxᶜ)
    (hin : ∀ X : C, IsDrawing ((RibbonPicture.ofGraph
        (withLoops R K.toFramedLink (fun _ => X) hdK).1).restrict closedBox)
      (SlicedTangle.id (Coupon := Box C) [(X, true), p]))
    (hrow : ∀ X : C,
      IsStraightRow (RibbonPicture.ofGraph (withLoops R K.toFramedLink (fun _ => X) hdK).1)
        [(X, true), p] x (-(1 + δ)) (-1) ∧
      IsStraightRow (RibbonPicture.ofGraph (withLoops R K.toFramedLink (fun _ => X) hdK).1)
        [(X, true), p] x' 1 (1 + δ))
    (hinX : IsDrawing ((RibbonPicture.ofGraph RX.1).restrict closedBox)
      (SlicedTangle.couponDiagram f))
    (hrowX : IsStraightRow (RibbonPicture.ofGraph RX.1) [(G, true), p] x (-(1 + δ)) (-1) ∧
      IsStraightRow (RibbonPicture.ofGraph RX.1) [(G, true), p] x' 1 (1 + δ))
    (hL : Disjoint L.toFramedLink.image (columnBox (-(1 + δ)) (1 + δ))) :
    kirbyValue k ρ (redLoops ρ (redLoops ρ R K hdK) L hdL) =
      kirbyValue k ρ (redLoops ρ RX L hdX) := by
  classical
  have : Limits.HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  have := infinite_obj_of_isFusionCategory k (C := C)
  obtain ⟨F, j, hj⟩ := exists_isRightDualCoend k (homOrthogonal_rep (C := C))
    (fun s g =>
      ⟨_, ((HasScalarEnd_o.bijective_smul_id (k := k) (X := s.rep)).2 g).choose_spec.symm⟩)
    (nonempty_decomposition (C := C))
  have him : ∀ col, (withLoops R K.toFramedLink col hdK).1.image =
      K.toFramedLink.image ∪ R.1.image := fun col => image_withLoops R _ col hdK
  have hdL' := hdL
  rw [redLoops, him, disjoint_union_right] at hdL'
  obtain ⟨hLK, hLR⟩ := hdL'
  have hcube : Disjoint L.toFramedLink.image closedBox :=
    hL.mono_right (closedBox_subset_columnBox hδ.le)
  have hlo := hL.mono_right (columnBox_subset (le_refl (-(1 + δ))) (by linarith : -1 ≤ 1 + δ))
  have hhi := hL.mono_right (columnBox_subset (by linarith : -(1 + δ) ≤ 1) (le_refl (1 + δ)))
  -- all loops at once
  let U := K.toFramedLink.union L.toFramedLink hLK.symm
  let e : Fin U.numComponents ≃
      Fin K.toFramedLink.numComponents ⊕ Fin L.toFramedLink.numComponents := finSumFinEquiv.symm
  have he : ∀ i, U.band i = Sum.elim K.toFramedLink.band L.toFramedLink.band (e i) := fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · show Fin.append K.toFramedLink.band L.toFramedLink.band (Fin.castAdd _ j) = _
      rw [Fin.append_left]
      show _ = Sum.elim K.toFramedLink.band L.toFramedLink.band
        (finSumFinEquiv.symm (Fin.castAdd _ j))
      rw [finSumFinEquiv_symm_apply_castAdd]
      rfl
    · show Fin.append K.toFramedLink.band L.toFramedLink.band (Fin.natAdd _ j) = _
      rw [Fin.append_right]
      show _ = Sum.elim K.toFramedLink.band L.toFramedLink.band
        (finSumFinEquiv.symm (Fin.natAdd _ j))
      rw [finSumFinEquiv_symm_apply_natAdd]
      rfl
  have hdU : Disjoint U.image R.1.image := by
    rw [FramedLink.image_union]
    exact hdK.union_left hLR
  have hiso : (redLoops ρ (redLoops ρ R K hdK) L hdL).IsIsotopic
      (withLoops R U (fun _ => ρ) hdU) := by
    have h := withLoops_withLoops_isIsotopic e he (fun _ => ρ) (fun _ => ρ) hdU hdK hdL
    rw [show (fun i => Sum.elim (fun _ => ρ) (fun _ => ρ) (e i)) = fun _ => ρ from
      funext fun i => by cases e i <;> rfl] at h
    exact .symm _ _ h
  rw [kirbyValue_eq_of_isIsotopic ρ hiso, kirbyValue_withLoops_of_forall_ne hρR, redLoops,
    kirbyValue_withLoops_of_forall_ne hρX, valueWithLoops_of_disjoint hdU,
    valueWithLoops_of_disjoint hdX]
  -- the colours of the loop and of the others
  let _ : Unique (Fin K.toFramedLink.numComponents) :=
    { default := ⟨0, show 0 < K.numComponents by omega⟩
      uniq := fun a => Fin.ext (by
        have := a.isLt
        have : K.toFramedLink.numComponents = 1 := hK
        show a.1 = 0
        omega) }
  let E : (Fin U.numComponents → Canon.SimpleClass C) ≃
      Canon.SimpleClass C × (Fin L.toFramedLink.numComponents → Canon.SimpleClass C) :=
    ((e.arrowCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)).trans
      ((Equiv.funUnique _ _).prodCongr (Equiv.refl _))
  rw [← E.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  -- one term
  let RL := withLoops R L.toFramedLink (fun i => (g i).rep) hLR
  have hRL : Disjoint K.toFramedLink.image RL.1.image := by
    rw [image_withLoops]
    exact disjoint_union_right.2 ⟨hLK.symm, hdK⟩
  have hun : ∀ (G₀ : ClosedGraph C) (A : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (col : Fin A.numComponents → C) (hd : Disjoint A.image G₀.1.image),
      RibbonPicture.ofGraph (withLoops G₀ A col hd).1 =
        (RibbonPicture.ofGraph (A.toRibbonGraph (Coupon := CouponColour C) col).1).union
          (RibbonPicture.ofGraph G₀.1) := fun G₀ A col hd =>
    RibbonPicture.ofGraph_union _ _ (by rwa [FramedLink.image_toRibbonGraph])
  have hpic : ∀ X, (RibbonPicture.ofGraph (withLoops RL K.toFramedLink (fun _ => X) hRL).1) =
      (RibbonPicture.ofGraph (L.toFramedLink.toRibbonGraph (Coupon := CouponColour C)
        fun i => (g i).rep).1).union
        (RibbonPicture.ofGraph (withLoops R K.toFramedLink (fun _ => X) hdK).1) := fun X => by
    rw [hun, hun, hun]
    exact Prod.ext (Set.union_left_comm _ _ _) (Set.union_left_comm _ _ _)
  have hU : ∀ X {Y : Set (EuclideanSpace ℝ (Fin 3))}, Disjoint L.toFramedLink.image Y →
      (RibbonPicture.ofGraph (withLoops RL K.toFramedLink (fun _ => X) hRL).1).restrict Y =
        (RibbonPicture.ofGraph (withLoops R K.toFramedLink (fun _ => X) hdK).1).restrict Y := by
    intro X Y hY
    have h := restrict_withLoops (withLoops R K.toFramedLink (fun _ => X) hdK) L.toFramedLink
      (fun i => (g i).rep) ((him _).symm ▸ disjoint_union_right.2 ⟨hLK, hLR⟩) hY
    rw [← h, hpic X, hun (withLoops R K.toFramedLink (fun _ => X) hdK)]
  have hrowL : ∀ X {y : Fin 2 → ℝ} {lo hi : ℝ},
      IsStraightRow (RibbonPicture.ofGraph (withLoops R K.toFramedLink (fun _ => X) hdK).1)
        [(X, true), p] y lo hi → Disjoint L.toFramedLink.image (columnBox lo hi) →
      IsStraightRow (RibbonPicture.ofGraph (withLoops RL K.toFramedLink (fun _ => X) hRL).1)
        [(X, true), p] y lo hi := by
    intro X y lo hi h hd
    have h' := isStraightRow_withLoops (c := fun i => (g i).rep)
      (hd := (him _).symm ▸ disjoint_union_right.2 ⟨hLK, hLR⟩) h hd
    rwa [hpic X, ← hun (withLoops R K.toFramedLink (fun _ => X) hdK)]
  have key := value_coupon_eq_sum (k := k) hj emb proj hep (fun s => qdim k s.rep) hf
    (R := RL) (RX := withLoops RX L.toFramedLink (fun i => (g i).rep) hdX) K hK hRL hδ
    (x := x) (x' := x') ?_ (fun X => hU X hcube ▸ hin X)
    (fun X => ⟨hrowL X (hrow X).1 hlo, hrowL X (hrow X).2 hhi⟩)
    (by rw [restrict_withLoops _ _ _ _ hcube]; exact hinX)
    ⟨isStraightRow_withLoops hrowX.1 hlo, isStraightRow_withLoops hrowX.2 hhi⟩
  · show _ = (∏ i, qdim k (g i).rep) *
      value k (withLoops RX L.toFramedLink (fun i => (g i).rep) hdX)
    rw [key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hE : ∀ i, E.symm (s, g) i = Sum.elim (fun _ => s) g (e i) := fun i => by
      simp only [E, Equiv.symm_trans_apply]
      cases hi : e i <;> simp [hi, Equiv.sumArrowEquivProdArrow]
    have hprod : ∏ i, qdim k (E.symm (s, g) i).rep = (∏ i, qdim k (g i).rep) * qdim k s.rep := by
      simp only [hE]
      rw [Equiv.prod_comp e (fun z => qdim k (Sum.elim (fun _ => s) g z).rep),
        Fintype.prod_sum_type, Fintype.prod_unique, mul_comm]
      rfl
    rw [hprod, mul_assoc]
    refine congrArg _ (congrArg _ (value_eq_of_isIsotopic ?_))
    have h := withLoops_withLoops_isIsotopic (e.trans (Equiv.sumComm _ _))
      (fun i => by rw [he i]; rcases hi : e i with a | a <;> simp [hi]) (fun i => (g i).rep)
      (fun _ => s.rep) hdU hLR hRL
    rwa [show ((fun t : Canon.SimpleClass C => t.rep) ∘ E.symm (s, g)) =
      fun i => Sum.elim (fun a => (g a).rep) (fun _ => s.rep)
        ((e.trans (Equiv.sumComm _ _)) i) from funext fun i => by
      simp only [Function.comp_apply, hE, Equiv.trans_apply, Equiv.sumComm_apply]
      cases e i <;> rfl]
  · rw [hpic G, hun RX, RibbonPicture.restrict_union, RibbonPicture.restrict_union]
    exact congrArg _ hout

end SkeinStructure.GraphBasis

end

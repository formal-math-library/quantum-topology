/-
Bent arrows of `B` acting by zero on a module over `T^lam`.
-/
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.Bending
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.Components
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.DownMate
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.WeightLift
import Canon.Bridge.Proofs.KLR.ToOtherHalf
import Canon.Bridge.Proofs.Stendhal.GeneralEmptyWeights

/-!
# Bent arrows at a module over one content

If an arrow of Rouquier's category `B`, bent to downward strands, acts by zero at a module over
`T^lam`, then its element of the KLR algebra gives zero appended to the right of every image of
the module in the component of a content.

* `Canon.Stendhal.Components.preElt_mul_shiftWord`: the element of a span of diagrams on added
  strands.
* `Canon.Stendhal.Components.exists_hom_upWord`: maps into words of the free modules.
* `Canon.Stendhal.Components.appendBlack_halfOther_eq_zero`: the statement.
-/

noncomputable section

open CategoryTheory PresentedBicategory
open scoped ModuleCat.Algebra TensorProduct

namespace Canon.Stendhal.Components

open TensorProductAlgebra (appendBlack)
open KacMoody (act upWord HalfGen HalfHom halfCells halfRel halfOther leftReg leftDom leftCod)
open KacMoody.ActionBridge (model Kills weightLift weightObj evalHom)

universe u v w

open scoped Classical

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k] {ℓ : ℕ}
  {lam : Fin ℓ → I → ℕ} {ν : Multiset I} {β ν₀ : I →₀ ℕ} (hν : Finsupp.toMultiset β = ν)
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : _root_.KLR.IsParameterPolynomials C Q)

include hν in
/-- On added strands a span of diagrams of `B` appends its element of the KLR algebra. -/
theorem preElt_mul_shiftWord {x y : List I} (hx : (x : Multiset I) = ν)
    {m : PreCell k I (HalfGen I)} (hm : m ∈ halfCells k x y)
    (b : Components hQ.toOther lam) :
    (preElt hQ.toOther lam m).unop (ν₀ + β) * shiftWord hQ.toOther lam x b (ν₀ + β) =
      appendBlack hQ.toOther lam ν₀ β
        (b ν₀ ⊗ₜ halfOther hν hQ x y (Hom₂.mk (fun _ x y => halfRel k Q x y) m hm)) := by
  induction hm using Submodule.span_induction generalizing b with
  | zero =>
    rw [map_zero, MulOpposite.unop_zero, Pi.zero_apply, zero_mul,
      show Hom₂.mk (fun _ x y => halfRel k Q x y) (0 : PreCell k I (HalfGen I)) _ =
        (0 : HalfHom Q x y) from rfl, map_zero, TensorProduct.tmul_zero, map_zero]
  | add m m' hm hm' ih ih' =>
    rw [map_add, MulOpposite.unop_add, Pi.add_apply, add_mul, ih, ih', ← map_add,
      ← TensorProduct.tmul_add, ← map_add]
    rfl
  | smul r m hm ih =>
    rw [map_smul, MulOpposite.unop_smul, Pi.smul_apply, smul_mul_assoc, ih, ← map_smul,
      ← TensorProduct.tmul_smul, ← map_smul]
    rfl
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing x b with
    | nil =>
      rw [isDiag_nil_iff] at hd
      subst hd
      simp only [List.map_nil, List.prod_nil, map_one, MulOpposite.unop_one, Pi.one_apply, one_mul]
      refine (shiftWord_apply_add b (⟨x, hx.trans hν.symm⟩ : KLR.Seq β)).trans ?_
      rw [← KacMoody.halfOther_one hν hQ (⟨x, hx.trans hν.symm⟩ : KLR.Seq β) rfl]
      rfl
    | cons l d ih =>
      obtain ⟨h1, h2, h3, hd⟩ := hd
      obtain ⟨u, ⟨i, o⟩, v⟩ := l
      subst h3
      let y' := u ++ HalfGen.cod (i, o) ++ v
      have hperm : (y' : Multiset I) = ν := by
        refine Eq.trans ?_ hx
        cases o with
        | none => rfl
        | some j =>
          exact Multiset.coe_eq_coe.2 (((List.Perm.swap i j []).append_left u).append_right v)
      let s' : KLR.Seq β := ⟨y', hperm.trans hν.symm⟩
      let s : KLR.Seq β := ⟨u ++ HalfGen.dom (i, o) ++ v, hx.trans hν.symm⟩
      have hl := prod_mem_cells (k := k) (d := [(u, (i, o), v)])
        (show IsDiag (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
          HalfGen.cod () (u ++ HalfGen.dom (i, o) ++ v) y' [(u, (i, o), v)] from
          ⟨h1, h2, rfl, isDiag_nil _ _⟩)
      rw [List.map_singleton, List.prod_singleton] at hl
      have hlayer : layerElt hQ.toOther lam (u, (i, o), v) (ν₀ + β) *
          shiftWord hQ.toOther lam (u ++ HalfGen.dom (i, o) ++ v) b (ν₀ + β) =
          appendBlack hQ.toOther lam ν₀ β (b ν₀ ⊗ₜ halfOther hν hQ _ y'
            (Hom₂.mk (fun _ x y => halfRel k Q x y) _ hl)) := by
        cases o with
        | none =>
          have hs : s.1 = u ++ i :: v := by simp [s, HalfGen.dom]
          refine (layerElt_dot_mul_shiftWord b (s := s) hs).trans ?_
          have e : ∀ {p q : List I}, p = u ++ i :: v → q = u ++ i :: v →
              ∀ hc : KacMoody.halfDot k u i v ∈ halfCells k p q,
                halfOther hν hQ p q (Hom₂.mk (fun _ x y => halfRel k Q x y) _ hc) =
                  Canon.KLR.x hQ.toOther β u.length * Canon.KLR.e hQ.toOther s := by
            rintro p q rfl rfl hc
            exact KacMoody.halfOther_halfDot hν hQ s hs
          exact congrArg (fun r => appendBlack hQ.toOther lam ν₀ β (b ν₀ ⊗ₜ r))
            (e (by simp [HalfGen.dom]) (by simp [y', HalfGen.cod]) hl).symm
        | some j =>
          have hs : s.1 = u ++ i :: j :: v := by simp [s, HalfGen.dom]
          refine (layerElt_cross_mul_shiftWord b (s := s) hs).trans ?_
          have e : ∀ {p q : List I}, p = u ++ i :: j :: v → q = u ++ j :: i :: v →
              ∀ hc : KacMoody.halfCross k u i j v ∈ halfCells k p q,
                halfOther hν hQ p q (Hom₂.mk (fun _ x y => halfRel k Q x y) _ hc) =
                  Canon.KLR.tau hQ.toOther β u.length * Canon.KLR.e hQ.toOther s := by
            rintro p q rfl rfl hc
            exact KacMoody.halfOther_halfCross hν hQ s hs
          exact congrArg (fun r => appendBlack hQ.toOther lam ν₀ β (b ν₀ ⊗ₜ r))
            (e (by simp [HalfGen.dom]) (by simp [y', HalfGen.cod]) hl).symm
      have hl' : halfOther hν hQ _ y' (Hom₂.mk (fun _ x y => halfRel k Q x y) _ hl) =
          Canon.KLR.e hQ.toOther s' *
            halfOther hν hQ _ y' (Hom₂.mk (fun _ x y => halfRel k Q x y) _ hl) := by
        rw [← KacMoody.halfOther_one hν hQ s' rfl, ← KacMoody.halfOther_comp, Hom₂.comp_one]
      have hih := ih hperm (1 : Components hQ.toOther lam) hd
      have hrhs : ∀ hc : (List.map (FreeAlgebra.ι k) ((u, (i, o), v) :: d)).prod ∈
          halfCells k (u ++ HalfGen.dom (i, o) ++ v) y,
          halfOther hν hQ y' y (Hom₂.mk (fun _ x y => halfRel k Q x y) _ (prod_mem_cells hd)) *
            halfOther hν hQ _ y' (Hom₂.mk (fun _ x y => halfRel k Q x y) _ hl) =
          halfOther hν hQ (u ++ HalfGen.dom (i, o) ++ v) y
            (Hom₂.mk (fun _ x y => halfRel k Q x y) _ hc) := fun hc => by
        rw [← KacMoody.halfOther_comp]
        rfl
      refine Eq.trans ?_ (congrArg (fun r => appendBlack hQ.toOther lam ν₀ β (b ν₀ ⊗ₜ r))
        (hrhs _))
      have hsplit : (MulOpposite.unop (preElt hQ.toOther lam
            (List.map (FreeAlgebra.ι k) ((u, (i, o), v) :: d)).prod)) (ν₀ + β) =
          (MulOpposite.unop (preElt hQ.toOther lam (List.map (FreeAlgebra.ι k) d).prod)) (ν₀ + β) *
            layerElt hQ.toOther lam (u, (i, o), v) (ν₀ + β) := by
        simp [preElt_ι]
      rw [hsplit]
      refine (mul_assoc _ _ _).trans ((congrArg (_ * ·) hlayer).trans ?_)
      rw [hl', ← one_mul (b ν₀), ← Algebra.TensorProduct.tmul_mul_tmul, map_mul,
        ← shiftWord_one_apply s', ← mul_assoc, hih, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, Pi.one_apply, one_mul, ← hl']

variable {X : Type w} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}

/-- An additive map to the component of a content that is linear for it gives a map into the word
of raising letters of the free module over the content of the word below it. -/
theorem exists_hom_upWord (M : ModuleCat.{max u v} (Components hQ.toOther lam))
    (φ : M →+ TensorProductAlgebra hQ.toOther lam ν₀)
    (hφ : ∀ (b : Components hQ.toOther lam) (m : M), φ (b • m) = b ν₀ * φ m) (s : KLR.Seq β) :
    ∃ f : M ⟶ wordObj (model (action hQ.toOther lam) h).map (upWord s.1)
        ((ModuleCat.restrictScalars
          (Pi.evalRingHom (fun μ => TensorProductAlgebra hQ.toOther lam μ) (ν₀ + β))).obj
          (ModuleCat.of _ (TensorProductAlgebra hQ.toOther lam (ν₀ + β)))),
      ∀ m, (upVal hQ.toOther lam h _ s.1 (f.hom m) :
          TensorProductAlgebra hQ.toOther lam (ν₀ + β)) =
        appendBlack hQ.toOther lam ν₀ β (φ m ⊗ₜ KLR.e hQ.toOther s) := by
  let F := (ModuleCat.restrictScalars
    (Pi.evalRingHom (fun μ => TensorProductAlgebra hQ.toOther lam μ) (ν₀ + β))).obj
    (ModuleCat.of _ (TensorProductAlgebra hQ.toOther lam (ν₀ + β)))
  let inc : TensorProductAlgebra hQ.toOther lam (ν₀ + β) → F := fun z => z
  have hfix : ∀ m, shiftWord hQ.toOther lam s.1 1 •
      inc (appendBlack hQ.toOther lam ν₀ β (φ m ⊗ₜ KLR.e hQ.toOther s)) =
      inc (appendBlack hQ.toOther lam ν₀ β (φ m ⊗ₜ KLR.e hQ.toOther s)) := fun m => by
    show shiftWord hQ.toOther lam s.1 1 (ν₀ + β) *
        appendBlack hQ.toOther lam ν₀ β (φ m ⊗ₜ KLR.e hQ.toOther s) =
      appendBlack hQ.toOther lam ν₀ β (φ m ⊗ₜ KLR.e hQ.toOther s)
    rw [shiftWord_one_apply, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      KLR.e_mul_self]
  choose g hg using fun m => exists_upVal_eq (h := h) s.1 (hfix m)
  refine ⟨ModuleCat.ofHom
    { toFun := g
      map_add' := fun m m' => upVal_injective s.1 ?_
      map_smul' := fun b m => upVal_injective s.1 ?_ }, hg⟩
  · rw [map_add, hg, hg, hg]
    show appendBlack hQ.toOther lam ν₀ β (φ (m + m') ⊗ₜ KLR.e hQ.toOther s) = _
    rw [map_add, TensorProduct.add_tmul, map_add]
    rfl
  · rw [RingHom.id_apply, upVal_smul, hg, hg]
    show appendBlack hQ.toOther lam ν₀ β (φ (b • m) ⊗ₜ KLR.e hQ.toOther s) =
      shiftWord hQ.toOther lam s.1 b (ν₀ + β) *
        appendBlack hQ.toOther lam ν₀ β (φ m ⊗ₜ KLR.e hQ.toOther s)
    rw [shiftWord_apply_add, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, KLR.e_mul_self, hφ]

variable {Λ : X} {c : X → I → kˣ}

/-- **Bent arrows that act by zero.** If the bent arrow of `B` acts by zero at a module of the
weight of the content `ν₀`, then its element appended to the right of the images of the module in
this component is zero. -/
theorem appendBlack_halfOther_eq_zero (hw : IsHighestWeight C lam α h Λ)
    (hkill : Kills (weightLift (D := C)
      (isRepresentationOn_action (P := hQ.toOther) (lam := lam) hw).isWeighted) Q c)
    (hQ0 : ∀ i, Q i i = 0)
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t)) {a : X}
    {M : ModuleCat.{max u v} (Components hQ.toOther lam)}
    (hM : InWeight hQ.toOther lam α Λ M a) (ha : generalWeight α Λ (contentBlock ν₀) = a)
    {x y : List I} (hx : (x : Multiset I) = ν) (t : HalfHom Q x y)
    (h0 : evalHom hkill (weightObj _ M hM) _ _
      (KacMoody.Spanning.downHom (R := fun lam s t => KacMoody.coreRel k α Q lam s t ∪
        KacMoody.extendedRel k α h c lam s t) hQ0 hQs a x y t) = 0)
    (φ : M →+ TensorProductAlgebra hQ.toOther lam ν₀)
    (hφ : ∀ (b : Components hQ.toOther lam) (m : M), φ (b • m) = b ν₀ * φ m) (m : M) :
    appendBlack hQ.toOther lam ν₀ β (φ m ⊗ₜ halfOther hν hQ x y t) = 0 := by
  let s : KLR.Seq β := ⟨x, hx.trans hν.symm⟩
  obtain ⟨f, hf⟩ := exists_hom_upWord (h := h) hQ M φ hφ s
  let b := generalWeight α Λ (contentBlock (ν₀ + β))
  have hN : InWeight hQ.toOther lam α Λ ((ModuleCat.restrictScalars
      (Pi.evalRingHom (fun μ => TensorProductAlgebra hQ.toOther lam μ) (ν₀ + β))).obj
      (ModuleCat.of _ (TensorProductAlgebra hQ.toOther lam (ν₀ + β)))) b :=
    inWeight_restrictScalars rfl _
  have hab : wordAct (act α) (upWord x) b = a := by
    have hsum : ∀ (l : List I) (z : X), wordAct (act α) (upWord l) z = z + (l.map α).sum := by
      intro l
      induction l with
      | nil => simp
      | cons i l ih => intro z; simp [KacMoody.act, ih]; abel
    obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀, ν₀ = Multiset.toFinsupp μ₀ :=
      ⟨Finsupp.toMultiset ν₀, (Finsupp.toMultiset_toFinsupp ν₀).symm⟩
    have hβ : β = Multiset.toFinsupp (x : Multiset I) := by
      rw [hx, ← hν, Finsupp.toMultiset_toFinsupp]
    rw [hsum, ← ha]
    simp only [b, hμ₀, hβ, ← map_add, generalWeight_contentBlock_toFinsupp, Multiset.map_add,
      Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe]
    abel
  have hmate := KacMoody.ActionBridge.comp_evalHom_upHom₂_eq_zero hkill
    (KacMoody.ActionBridge.isNaturalOn_weightLift _) hQ0 hQs hw.coroot_root
    (weightObj _ M hM) (weightObj _ _ hN) hab f t h0
  obtain ⟨m₀, hm₀, rfl⟩ := Hom₂.exists_mk t
  let F : ModuleCat.{max u v} (Components hQ.toOther lam) := (ModuleCat.restrictScalars
    (Pi.evalRingHom (fun μ => TensorProductAlgebra hQ.toOther lam μ) (ν₀ + β))).obj
    (ModuleCat.of _ (TensorProductAlgebra hQ.toOther lam (ν₀ + β)))
  have key : upVal hQ.toOther lam h F y (((model (action hQ.toOther lam) h).eval F (upWord x)
      (upWord y) (KacMoody.halfUp k α b m₀)).hom (f.hom m)) = 0 := by
    rw [← subst_imgUA_halfUp c]
    exact (congrArg (fun g => upVal hQ.toOther lam h F y (g.hom m)) hmate).trans (map_zero _)
  rw [upVal_eval_halfUp b α hm₀] at key
  have hval := preElt_mul_shiftWord (ν₀ := ν₀) hν hQ hx hm₀
    (Pi.single ν₀ (φ m) : Components hQ.toOther lam)
  have hs : shiftWord hQ.toOther lam x (Pi.single ν₀ (φ m)) (ν₀ + β) =
      appendBlack hQ.toOther lam ν₀ β (φ m ⊗ₜ KLR.e hQ.toOther s) :=
    (shiftWord_apply_add _ s).trans (by rw [Pi.single_eq_same])
  rw [Pi.single_eq_same, hs, ← hf m] at hval
  exact hval.symm.trans key

end Canon.Stendhal.Components

end

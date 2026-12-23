/-
The values of bent arrows of Rouquier's category on free modules.
-/
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.Cups

/-!
# Bent arrows

An arrow of Rouquier's category of quiver Hecke algebras, bent to downward strands, sends the
generator of the image under one word of lowering letters to the product of its element with the
generator of the other.

* `Canon.Stendhal.Components.evalHom_downHom_lowerGen`: the value.
-/

noncomputable section

open CategoryTheory PresentedBicategory
open scoped ModuleCat.Algebra

namespace Canon.Stendhal.Components

open KacMoody (Letter Gen act upWord invReg invDeg leftReg leftDom leftCod coreRel extendedRel
  HalfGen HalfHom halfUp imgUA)
open KacMoody.ActionBridge (model weightLift evalHom)
open KacMoody.Spanning (Fword Eword cupsP capsP downHom)

universe u v w

open scoped Classical

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k] {ℓ : ℕ}
  {P : KLRParameters C.toOther k} {lam : Fin ℓ → I → ℕ} {X : Type w} [AddCommGroup X]
  {α : I → X} {h : I → X →+ ℤ} {Λ : X} {hw : IsHighestWeight C lam α h Λ}
  {c : X → I → kˣ}

/-- A module, at an equal weight. -/
abbrev reweight {x x' : X} (hx : x = x') (N : WeightModules hw P x) : WeightModules hw P x' :=
  ⟨N.module, N.grade, hx ▸ N.isGraded⟩

variable (c) in
/-- Reading dots and crossings in the other presentation changes nothing. -/
theorem subst_imgUA_halfUp (a : X) (m : PreCell k I (HalfGen I)) :
    subst (imgUA k α h c) (halfUp k α a m) = halfUp k α a m := by
  have key : (subst (imgUA k α h c)).comp (halfUp k α a) = halfUp k α a := by
    apply FreeAlgebra.hom_ext
    funext l
    obtain ⟨u, ⟨i, _ | j⟩, v⟩ := l
    · simp [KacMoody.halfUp_ι, HalfGen.up, imgUA, Gen.dot, KacMoody.gen, whisk_ι]
    · simp [KacMoody.halfUp_ι, HalfGen.up, imgUA, Gen.cross, KacMoody.gen, whisk_ι]
  exact DFunLike.congr_fun key m

variable (hkill : KacMoody.ActionBridge.Kills
  (weightLift (D := C) (isRepresentationOn_action (P := P) (lam := lam) hw).isWeighted) P.Q c)
  [KacMoody.HasCoreRel α P.Q (fun lam x y => coreRel k α P.Q lam x y ∪ extendedRel k α h c lam x y)]

/-- A bent arrow is the cups, the arrow on upward strands, and the caps. -/
theorem downHom_eq_comp (hQ0 : ∀ i, P.Q i i = 0)
    (hQs : ∀ s t, P.Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (P.Q s t))
    (a : X) {x y : List I} (t : HalfHom P.Q x y)
    (γ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) a []
      (Eword x ++ (Fword x).reverse))
    (hγ : ∀ (a' : X) (ur v : List (Letter I)) (hv : wordAct (act α) v a' = a),
      ActsOn (cupsP a' ur v x : Module.End k (KacMoody.UFam k α
          (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) a'))
        (ur.reverse ++ v) (ur.reverse ++ (Eword x ++ (Fword x).reverse) ++ v)
        (Hom₂.whisker ur.reverse v hv (by simp) rfl γ))
    (κ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t)
      (wordAct (act α) (Fword x).reverse a) ((Fword y).reverse ++ Eword y) [])
    (hκ : ∀ (a' : X) (ur v : List (Letter I))
        (hv : wordAct (act α) v a' = wordAct (act α) (Fword x).reverse a),
      ActsOn (capsP a' ur v y : Module.End k (KacMoody.UFam k α
          (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) a'))
        (ur.reverse ++ ((Fword y).reverse ++ Eword y) ++ v) (ur.reverse ++ v)
        (Hom₂.whisker ur.reverse v hv rfl (by simp) κ)) :
    downHom hQ0 hQs a x y t = Hom₂.comp (Hom₂.comp
      (Hom₂.whisker (Fword y).reverse [] (wordAct_nil a) (by simp) (by simp) γ :
        Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
          (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) a
          (Fword y).reverse ((Fword y).reverse ++ (Eword x ++ (Fword x).reverse)))
      (Hom₂.whisker (Fword y).reverse (Fword x).reverse rfl (List.append_assoc _ _ _)
        (List.append_assoc _ _ _)
        (KacMoody.upHom₂ (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) hQ0 hQs
          KacMoody.HasCoreRel.sub (wordAct (act α) (Fword x).reverse a) x y t)))
      (Hom₂.whisker [] (Fword x).reverse rfl
        (List.append_assoc (Fword y).reverse (Eword y) (Fword x).reverse) (by simp) κ) := by
  obtain ⟨g, hg, rfl⟩ := Hom₂.exists_mk γ
  obtain ⟨e, he, rfl⟩ := Hom₂.exists_mk κ
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk t
  have h1 := hγ a (Fword y ++ []) [] (wordAct_nil a)
  have h2 := hκ a [] ((Fword x).reverse ++ []) (by rw [List.append_nil])
  have h := KacMoody.Spanning.actsOn_upOp (α := α)
    (R := fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) hQ0 hQs a
    (Fword y ++ []) ((Fword x).reverse ++ []) (Hom₂.mk _ m hm)
  erw [Hom₂.whisker_mk] at h h1 h2
  erw [Hom₂.whisker_mk, Hom₂.whisker_mk, Hom₂.whisker_mk, Hom₂.comp_mk]
  have h1' := h1.congr_mk (x' := (Fword y).reverse)
    (y' := (Fword y).reverse ++ (Eword x ++ (Fword x).reverse)) (by simp) (by simp)
    (Hom₂.whisk_mem_cells_of_eq (Fword y).reverse [] (wordAct_nil a) (by simp) (by simp) hg)
    (by simp)
  have h2' := h2.congr_mk (x' := (Fword y).reverse ++ (Eword y ++ (Fword x).reverse))
    (y' := (Fword x).reverse) (by simp) (by simp)
    (Hom₂.whisk_mem_cells_of_eq [] (Fword x).reverse rfl
      (List.append_assoc (Fword y).reverse (Eword y) (Fword x).reverse) (by simp) he)
    (by simp)
  have h' := h.congr_mk (x' := (Fword y).reverse ++ (Eword x ++ (Fword x).reverse))
    (y' := (Fword y).reverse ++ (Eword y ++ (Fword x).reverse)) (by simp) (by simp)
    (Hom₂.whisk_mem_cells_of_eq (Fword y).reverse (Fword x).reverse rfl (List.append_assoc _ _ _)
      (List.append_assoc _ _ _) (KacMoody.halfUp_mem_cells _ hm)) (by simp)
  have hmul := (h1'.mul h').mul h2'
  rw [mul_assoc] at hmul
  exact hmul.opEntry_eq

/-- A bent arrow sends the generator of one word to the product of its element with the generator
of the other. -/
theorem evalHom_downHom_lowerGen (hQ0 : ∀ i, P.Q i i = 0)
    (hQs : ∀ s t, P.Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (P.Q s t))
    (a : X) {x y : List I} (hxy : y.Perm x) {m : PreCell k I (HalfGen I)}
    (hm : m ∈ cells k (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom
      HalfGen.cod () x y)
    (N : WeightModules hw P a) (g : N.module) :
    (evalHom hkill N (Fword y).reverse (Fword x).reverse
        (downHom hQ0 hQs a x y (Hom₂.mk _ m hm))).hom (lowerGen hkill y N g) =
      (preElt P lam m).unop • lowerGen hkill x N g := by
  obtain ⟨γ, -, hγ⟩ := KacMoody.Spanning.exists_cups_cell (k := k) (α := α)
    (R := fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) C h x a
  obtain ⟨κ, -, hκ⟩ := KacMoody.Spanning.exists_caps_cell (k := k) (α := α)
    (R := fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) C h hw.coroot_root y
    (wordAct (act α) (Fword x).reverse a)
  rw [downHom_eq_comp hQ0 hQs a _ γ hγ κ hκ, KacMoody.ActionBridge.evalHom_comp,
    KacMoody.ActionBridge.evalHom_comp, KacMoody.upHom₂_mk]
  let Lx := wordModule (Fword x).reverse N
  have hax : wordAct (act α) (Eword x) (wordAct (act α) (Fword x).reverse a) = a :=
    KacMoody.Spanning.wordAct_Eword_Fword_reverse x a
  have hay : wordAct (act α) (Eword y) (wordAct (act α) (Fword x).reverse a) = a := by
    rw [show Eword y = upWord y from rfl, KacMoody.wordAct_upWord_of_perm hxy]
    exact hax
  -- the cups
  let Nγ := wordModule (Eword x ++ (Fword x).reverse) N
  let Nγ' : WeightModules hw P a := reweight (by rw [wordAct_append]; exact hax) Nγ
  let q : Nγ'.module := (evalHom hkill N [] (Eword x ++ (Fword x).reverse) γ).hom g
  let U : WeightModules hw P a := reweight hax (wordModule (upWord x) Lx)
  let V : WeightModules hw P a := reweight hay (wordModule (upWord y) Lx)
  have hU : Nγ'.module = U.module := FunctorModel.wordObj_append _ _ _ _
  let u₁ : U.module := (eqToHom hU).hom q
  let up := evalHom hkill Lx (upWord x) (upWord y)
    (Hom₂.mk _ (halfUp k α _ m) (KacMoody.halfUp_mem_cells _ hm))
  have hu : upVal P lam h Lx.module x u₁ = lowerGen hkill x N g :=
    upVal_evalHom_cups hkill x γ hγ N g u₁ (eqToHom_apply_heq hU q).symm
  have hv : upVal P lam h Lx.module y (up.hom u₁) =
      (preElt P lam m).unop • upVal P lam h Lx.module x u₁ := by
    show upVal P lam h Lx.module y
      (((model (action P lam) h).eval Lx.module (upWord x) (upWord y)
        (subst (imgUA k α h c) (halfUp k α _ m))).hom u₁) = _
    rw [subst_imgUA_halfUp]
    exact upVal_eval_halfUp _ α hm u₁
  have e1 : (evalHom hkill N (Fword y).reverse ((Fword y).reverse ++ (Eword x ++ (Fword x).reverse))
      (Hom₂.whisker (Fword y).reverse [] (wordAct_nil a) (by simp) (by simp) γ)).hom
        (lowerGen hkill y N g) ≍ lowerGen hkill y U u₁ :=
    (hom_apply_heq rfl (FunctorModel.wordObj_append _ _ _ _)
      (evalHom_whisker_heq hkill N _ _ (wordAct_nil a) _ _ γ N rfl) HEq.rfl).trans
      ((heq_of_eq (lowerGen_map hkill y (N := N) (L := Nγ')
        (evalHom hkill N [] (Eword x ++ (Fword x).reverse) γ) g)).trans
        (lowerGen_heq hkill y rfl hU (eqToHom_apply_heq hU q).symm))
  have hUV : ∀ z : List I, wordObj (model (action P lam) h).map
      ((Fword y).reverse ++ (Eword z ++ (Fword x).reverse)) N.module =
      wordObj (model (action P lam) h).map (Fword y).reverse
        (wordObj (model (action P lam) h).map (upWord z) Lx.module) := fun z => by
    rw [FunctorModel.wordObj_append, FunctorModel.wordObj_append]
    rfl
  have e2 := (hom_apply_heq (hUV x) (hUV y)
    (evalHom_whisker_heq hkill N (Fword y).reverse (Fword x).reverse rfl
      (List.append_assoc (Fword y).reverse (upWord x) (Fword x).reverse)
      (List.append_assoc (Fword y).reverse (upWord y) (Fword x).reverse)
      (Hom₂.mk _ (halfUp k α _ m) (KacMoody.halfUp_mem_cells _ hm)) Lx rfl) e1).trans
    (heq_of_eq (lowerGen_map hkill y (N := U) (L := V) (by exact up) u₁))
  have hW : wordObj (model (action P lam) h).map
      ((Fword y).reverse ++ (Eword y ++ (Fword x).reverse))
      N.module = wordObj (model (action P lam) h).map ((Fword y).reverse ++ Eword y) Lx.module := by
    rw [← List.append_assoc, FunctorModel.wordObj_append]
    rfl
  have hV : wordObj (model (action P lam) h).map (Fword y).reverse V.module =
      wordObj (model (action P lam) h).map ((Fword y).reverse ++ Eword y) Lx.module :=
    ((model (action P lam) h).wordObj_append (Fword y).reverse (Eword y) Lx.module).symm
  let w₂ : (wordObj (model (action P lam) h).map ((Fword y).reverse ++ Eword y) Lx.module :
      ModuleCat _) :=
    (eqToHom hV).hom (lowerGen hkill y V (up.hom u₁))
  have e3 := evalHom_caps_lowerGen hkill y κ hκ Lx (wordModule (upWord y) Lx) rfl (up.hom u₁)
    (up.hom u₁) HEq.rfl w₂ ((lowerGen_heq hkill y (N := wordModule (upWord y) Lx) (N' := V) hay rfl
      HEq.rfl).trans (eqToHom_apply_heq hV _).symm)
  have e4 := hom_apply_heq hW rfl
    (evalHom_whisker_heq hkill N [] (Fword x).reverse rfl
      (List.append_assoc (Fword y).reverse (Eword y) (Fword x).reverse)
      (List.nil_append (Fword x).reverse) κ Lx rfl) (e2.trans (eqToHom_apply_heq hV _).symm)
  exact eq_of_heq (e4.trans (heq_of_eq (e3.trans (hv.trans (congrArg _ hu)))))

end Canon.Stendhal.Components

end

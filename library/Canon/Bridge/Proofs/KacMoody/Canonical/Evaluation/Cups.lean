/-
The values of nested cups and caps on free modules.
-/
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.Lowering
import Canon.Lemmas.KacMoody.Canonical.Span.DownHom

/-!
# Nested cups and caps

The nested cups of the second duality send a generator to the generator of the image under the
word of lowering letters, read in the module, and the nested caps send the generator of the image
of an element back to that element.

* `Canon.Stendhal.Components.upVal_evalHom_cups`: the cups.
* `Canon.Stendhal.Components.evalHom_caps_lowerGen`: the caps.
-/

noncomputable section

open CategoryTheory PresentedBicategory
open scoped ModuleCat.Algebra

namespace Canon.Stendhal.Components

open KacMoody (Letter Gen act upWord invReg invDeg leftReg leftDom leftCod coreRel extendedRel)
open KacMoody.ActionBridge (model weightLift isNaturalOn_weightLift evalHom weightHom)
open KacMoody.Spanning (Fword Eword cupsP capsP)

universe u v w

open scoped Classical

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k] {ℓ : ℕ}
  {P : KLRParameters C.toOther k} {lam : Fin ℓ → I → ℕ} {X : Type w} [AddCommGroup X]
  {α : I → X} {h : I → X →+ ℤ} {Λ : X} {hw : IsHighestWeight C lam α h Λ}
  {c : X → I → kˣ}

/-- Equal maps at equal modules have equal values. -/
theorem hom_apply_heq {B : Type*} [Ring B] {M M' N N' : ModuleCat B} (hM : M = M') (hN : N = N')
    {f : M ⟶ N} {f' : M' ⟶ N'} (hf : f ≍ f') {m : M} {m' : M'} (hm : m ≍ m') :
    f.hom m ≍ f'.hom m' := by
  subst hM hN
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hm
  exact HEq.rfl

/-- A cast does not change an element. -/
theorem eqToHom_apply_heq {B : Type*} [Ring B] {M M' : ModuleCat B} (hM : M = M') (m : M) :
    (eqToHom hM).hom m ≍ m := by
  subst hM
  exact HEq.rfl

/-- Equal elements have equal values in the module. -/
theorem upVal_heq (x : List I) {M M' : ModuleCat.{max u v} (Components P lam)} (hM : M = M')
    {m : (wordObj (model (action P lam) h).map (upWord x) M : ModuleCat _)}
    {m' : (wordObj (model (action P lam) h).map (upWord x) M' : ModuleCat _)} (hm : m ≍ m') :
    upVal P lam h M x m ≍ upVal P lam h M' x m' := by
  subst hM
  obtain rfl := eq_of_heq hm
  exact HEq.rfl

variable (hkill : KacMoody.ActionBridge.Kills
  (weightLift (D := C) (isRepresentationOn_action (P := P) (lam := lam) hw).isWeighted) P.Q c)

/-- Words on the two sides act by their functors. -/
theorem evalHom_whisker_heq {a b : X} (N : WeightModules hw P a) (u v : List (Letter I))
    (hv : wordAct (act α) v a = b) {x y x' y' : List (Letter I)} (hx : u ++ x ++ v = x')
    (hy : u ++ y ++ v = y')
    (η : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) b x y)
    (N' : WeightModules hw P b) (hN : N'.module = wordObj (model (action P lam) h).map v N.module) :
    evalHom hkill N x' y' (Hom₂.whisker u v hv hx hy η) ≍
      (model (action P lam) h).wordMap u (evalHom hkill N' x y η) := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
  subst hx hy hv
  rw [Hom₂.whisker_mk, KacMoody.ActionBridge.evalHom_mk, KacMoody.ActionBridge.evalHom_mk,
    subst_whisk, (model (action P lam) h).eval_whisk N.module u v
      (KacMoody.ActionBridge.subst_mem (h := h) (c := c) hm), hN]
  exact (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)

/-- The cups of a longer word are a cup and the cups of the shorter one inside it. -/
theorem cups_cons (j : I) (x : List I) (b : X)
    (γ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) b []
      (Eword (j :: x) ++ (Fword (j :: x)).reverse))
    (hγ : ∀ (a : X) (ur v : List (Letter I)) (hv : wordAct (act α) v a = b),
      ActsOn (cupsP a ur v (j :: x) : Module.End k (KacMoody.UFam k α
          (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) a))
        (ur.reverse ++ v) (ur.reverse ++ (Eword (j :: x) ++ (Fword (j :: x)).reverse) ++ v)
        (Hom₂.whisker ur.reverse v hv (by simp) rfl γ))
    (γ' : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t)
      (wordAct (act α) [((-1 : ℤˣ), j)] b) [] (Eword x ++ (Fword x).reverse))
    (hγ' : ∀ (a : X) (ur v : List (Letter I))
        (hv : wordAct (act α) v a = wordAct (act α) [((-1 : ℤˣ), j)] b),
      ActsOn (cupsP a ur v x : Module.End k (KacMoody.UFam k α
          (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) a))
        (ur.reverse ++ v) (ur.reverse ++ (Eword x ++ (Fword x).reverse) ++ v)
        (Hom₂.whisker ur.reverse v hv (by simp) rfl γ')) :
    γ = Hom₂.comp (KacMoody.ActionBridge.lowerUnitClass j b)
      (Hom₂.whisker [((1 : ℤˣ), j)] [((-1 : ℤˣ), j)] rfl (by simp) (by simp) γ') := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk γ
  obtain ⟨m', hm', rfl⟩ := Hom₂.exists_mk γ'
  have h1 := hγ b [] [] (wordAct_nil b)
  rw [Hom₂.whisker_mk] at h1
  have h2 := hγ' b [((1 : ℤˣ), j)] [((-1 : ℤˣ), j)] rfl
  rw [Hom₂.whisker_mk] at h2
  have hl := actsOn_of_rep (R := fun lam s t =>
      coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t)
    (T := (KacMoody.Zlunit b [] j [] : Module.End k (KacMoody.UFam k α
      (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) b)))
    (Hom₂.whisk_mem_cells_of_eq ([] : List (Letter I)).reverse [] (wordAct_nil b) (x' := [])
      (y' := [((1 : ℤˣ), j), (-1, j)]) (by simp) (by simp)
      (KacMoody.gen_lunit_mem_cells b [] j [])) (by
        rw [List.reverse_nil, KacMoody.rep_whisk_gen k α b _ [] [] [] [] (Gen.lunit j)
          (wordAct_nil b)]
        rfl)
    fun g => KacMoody.P_Zlunit b [] [] j [] _ (by simp) g
  rw [KacMoody.ActionBridge.lowerUnitClass, Hom₂.whisker_mk, Hom₂.comp_mk]
  have e1 : Hom₂.whisker [] [] (wordAct_nil b) (by simp) (by simp) (Hom₂.mk _ m hm) =
      Hom₂.mk (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) m hm := by
    rw [Hom₂.whisker_mk]
    exact Hom₂.mk_congr (by rw [whisk_nil])
  refine Eq.trans ?_ ((hl.mul h2).congr_mk rfl (by simp) _ (by simp)).opEntry_eq
  exact ((h1.congr_mk (by simp) (by simp) hm (by simp [whisk_nil])).opEntry_eq).symm

/-- Nested cups send an element to the generator. -/
theorem upVal_evalHom_cups (x : List I) {b : X}
    (γ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) b []
      (Eword x ++ (Fword x).reverse))
    (hγ : ∀ (a : X) (ur v : List (Letter I)) (hv : wordAct (act α) v a = b),
      ActsOn (cupsP a ur v x : Module.End k (KacMoody.UFam k α
          (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) a))
        (ur.reverse ++ v) (ur.reverse ++ (Eword x ++ (Fword x).reverse) ++ v)
        (Hom₂.whisker ur.reverse v hv (by simp) rfl γ))
    (N : WeightModules hw P b) (g : N.module)
    (m : (wordObj (model (action P lam) h).map (upWord x)
      (wordObj (model (action P lam) h).map (Fword x).reverse N.module) : ModuleCat _))
    (hm : (evalHom hkill N [] (Eword x ++ (Fword x).reverse) γ).hom g ≍ m) :
    upVal P lam h _ x m = lowerGen hkill x N g := by
  induction x generalizing b with
  | nil =>
    obtain ⟨p, hp, rfl⟩ := Hom₂.exists_mk γ
    have h1 := hγ b [] [] (wordAct_nil b)
    rw [Hom₂.whisker_mk] at h1
    have e : Hom₂.mk (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) p hp =
        Hom₂.one _ b [] := by
      refine ((h1.congr_mk (by simp) (by simp) hp (by simp [whisk_nil])).opEntry_eq).symm.trans ?_
      exact (actsOn_wordProj (act := act α) (reg := Gen.reg leftReg) (dom := Gen.dom leftDom)
        (cod := Gen.cod leftCod) ([] : List (Letter I))).opEntry_eq
    rw [e] at hm
    exact eq_of_heq (hm.symm.trans
      (heq_of_eq (congrArg (fun φ => φ.hom g) (KacMoody.ActionBridge.evalHom_one hkill N []))))
  | cons j x ih =>
    obtain ⟨γ', -, hγ'⟩ := KacMoody.Spanning.exists_cups_cell (k := k) (α := α)
      (R := fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) C h x
      (wordAct (act α) [((-1 : ℤˣ), j)] b)
    rw [cups_cons j x b γ hγ γ' hγ', KacMoody.ActionBridge.evalHom_comp] at hm
    let L := wordModule [((-1 : ℤˣ), j)] N
    have hA : wordObj (model (action P lam) h).map (upWord x)
        (wordObj (model (action P lam) h).map (Fword (j :: x)).reverse N.module) =
        wordObj (model (action P lam) h).map (Eword x ++ (Fword x).reverse) L.module := by
      rw [FunctorModel.wordObj_append, ← wordObj_reverse_cons]
      rfl
    have hB : wordObj (model (action P lam) h).map (upWord x)
        (wordObj (model (action P lam) h).map (Fword x).reverse L.module) =
        wordObj (model (action P lam) h).map (Eword x ++ (Fword x).reverse) L.module :=
      (FunctorModel.wordObj_append _ _ _ _).symm
    let n₁ : (wordObj (model (action P lam) h).map [((1 : ℤˣ), j)] L.module : ModuleCat _) :=
      (evalHom hkill N [] [((1 : ℤˣ), j), (-1, j)]
        (KacMoody.ActionBridge.lowerUnitClass j b)).hom g
    let φ := evalHom hkill L [] (Eword x ++ (Fword x).reverse) γ'
    replace hm : (evalHom hkill N [((1 : ℤˣ), j), (-1, j)]
        (Eword (j :: x) ++ (Fword (j :: x)).reverse)
        (Hom₂.whisker [((1 : ℤˣ), j)] [((-1 : ℤˣ), j)] rfl (by simp) (by simp) γ')).hom n₁ ≍ m := hm
    have h2 : m ≍ ((model (action P lam) h).wordMap [((1 : ℤˣ), j)] φ).hom n₁ :=
      hm.symm.trans (hom_apply_heq rfl
        (congrArg ((model (action P lam) h).map ((1 : ℤˣ), j)).obj
          ((FunctorModel.wordObj_append _ _ _ _).trans hA))
        (evalHom_whisker_heq hkill N _ _ rfl _ _ γ' L rfl) HEq.rfl)
    have h3 : upVal P lam h (wordObj (model (action P lam) h).map (upWord x)
        (wordObj (model (action P lam) h).map (Fword (j :: x)).reverse N.module)) [j] m ≍
        φ.hom (lowerStep hkill j N g) :=
      (upVal_heq [j] hA h2).trans (heq_of_eq (upVal_wordMap [j] φ n₁))
    let m' : (wordObj (model (action P lam) h).map (upWord x)
        (wordObj (model (action P lam) h).map (Fword x).reverse L.module) : ModuleCat _) :=
      (eqToHom hB.symm).hom (φ.hom (lowerStep hkill j N g))
    have h4 := ih γ' hγ' L (lowerStep hkill j N g) m' (eqToHom_apply_heq _ _).symm
    refine eq_of_heq ((upVal_heq x (wordObj_reverse_cons j x N.module).symm
      (h3.trans (eqToHom_apply_heq _ _).symm)).trans ((heq_of_eq h4).trans
        (eqToHom_apply_heq _ _).symm))

/-- The generator depends on the module and the element alone. -/
theorem lowerGen_heq (x : List I) {y y' : X} (hy : y = y') {N : WeightModules hw P y}
    {N' : WeightModules hw P y'} (hN : N.module = N'.module) {g : N.module} {g' : N'.module}
    (hg : g ≍ g') : lowerGen hkill x N g ≍ lowerGen hkill x N' g' := by
  subst hy
  obtain ⟨M, Pc, hM⟩ := N
  obtain ⟨M', Pc', hM'⟩ := N'
  change M = M' at hN
  subst hN
  obtain rfl : Pc = Pc' := hM.2.trans hM'.2.symm
  obtain rfl := eq_of_heq hg
  exact HEq.rfl

/-- The counit takes the generator of an element back to the element. -/
theorem evalHom_lowerCounit_lowerStep (j : I) {y : X} (A : WeightModules hw P y)
    (z : (wordObj (model (action P lam) h).map [((1 : ℤˣ), j)] A.module : ModuleCat _)) :
    (evalHom hkill A [((-1 : ℤˣ), j), (1, j)] [] (KacMoody.ActionBridge.lowerCounitClass j y)).hom
        (lowerStep hkill j (wordModule [((1 : ℤˣ), j)] A) z) =
      upVal P lam h A.module [j] z := by
  have hz := congrArg (fun φ => φ.hom z)
    (KacMoody.ActionBridge.evalHom_zigzag_raise hkill j A)
  let L := wordModule [((1 : ℤˣ), j)] A
  let n₁ : (wordObj (model (action P lam) h).map [((1 : ℤˣ), j), (-1, j), (1, j)] A.module :
      ModuleCat _) :=
    (evalHom hkill L [] [((1 : ℤˣ), j), (-1, j)]
      (KacMoody.ActionBridge.lowerUnitClass j _)).hom z
  let φ := evalHom hkill A [((-1 : ℤˣ), j), (1, j)] [] (KacMoody.ActionBridge.lowerCounitClass j y)
  have h1 : (evalHom hkill A [((1 : ℤˣ), j)] [((1 : ℤˣ), j), (-1, j), (1, j)]
      (Hom₂.whisker [] [((1 : ℤˣ), j)] rfl rfl rfl
        (KacMoody.ActionBridge.lowerUnitClass j _))).hom z = n₁ :=
    eq_of_heq (hom_apply_heq rfl rfl (evalHom_whisker_heq hkill A _ _ rfl _ _ _ L rfl) HEq.rfl)
  have h2 : (evalHom hkill A [((1 : ℤˣ), j), (-1, j), (1, j)] [((1 : ℤˣ), j)]
      (Hom₂.whisker [((1 : ℤˣ), j)] [] (wordAct_nil y) (List.append_nil _) (List.append_nil _)
        (KacMoody.ActionBridge.lowerCounitClass j y))).hom n₁ =
      ((model (action P lam) h).wordMap [((1 : ℤˣ), j)] φ).hom n₁ :=
    eq_of_heq (hom_apply_heq rfl rfl
      (evalHom_whisker_heq hkill A _ _ (wordAct_nil y) _ _ _ A rfl) HEq.rfl)
  have h3 : ((model (action P lam) h).wordMap [((1 : ℤˣ), j)] φ).hom n₁ = z := by
    rw [← h2, ← h1]
    exact hz
  exact (upVal_wordMap [j] φ n₁).symm.trans (congrArg (upVal P lam h A.module [j]) h3)

/-- The caps of a longer word are a cap inside the caps of the shorter one. -/
theorem caps_cons (j : I) (x : List I) (b : X)
    (κ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) b
      ((Fword (j :: x)).reverse ++ Eword (j :: x)) [])
    (hκ : ∀ (a : X) (ur v : List (Letter I)) (hv : wordAct (act α) v a = b),
      ActsOn (capsP a ur v (j :: x) : Module.End k (KacMoody.UFam k α
          (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) a))
        (ur.reverse ++ ((Fword (j :: x)).reverse ++ Eword (j :: x)) ++ v) (ur.reverse ++ v)
        (Hom₂.whisker ur.reverse v hv rfl (by simp) κ))
    (κ' : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) b
      ((Fword x).reverse ++ Eword x) [])
    (hκ' : ∀ (a : X) (ur v : List (Letter I)) (hv : wordAct (act α) v a = b),
      ActsOn (capsP a ur v x : Module.End k (KacMoody.UFam k α
          (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) a))
        (ur.reverse ++ ((Fword x).reverse ++ Eword x) ++ v) (ur.reverse ++ v)
        (Hom₂.whisker ur.reverse v hv rfl (by simp) κ')) :
    κ = Hom₂.comp (Hom₂.whisker (Fword x).reverse (Eword x) rfl (by simp) (by simp)
      (KacMoody.ActionBridge.lowerCounitClass j (wordAct (act α) (Eword x) b))) κ' := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk κ
  obtain ⟨m', hm', rfl⟩ := Hom₂.exists_mk κ'
  have h1 := hκ b [] [] (wordAct_nil b)
  rw [Hom₂.whisker_mk] at h1
  have h2 := hκ' b [] [] (wordAct_nil b)
  rw [Hom₂.whisker_mk] at h2
  have hl := actsOn_of_rep (R := fun lam s t =>
      coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t)
    (T := (KacMoody.Zlcounit b (Fword x ++ []) j (Eword x ++ []) : Module.End k (KacMoody.UFam k α
      (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) b)))
    (Hom₂.whisk_mem_cells_of_eq (Fword x).reverse (Eword x) rfl
      (x' := ([] : List (Letter I)).reverse ++ ((Fword (j :: x)).reverse ++ Eword (j :: x)) ++ [])
      (y' := ([] : List (Letter I)).reverse ++ ((Fword x).reverse ++ Eword x) ++ [])
      (by simp) (by simp)
      (KacMoody.gen_lcounit_mem_cells (wordAct (act α) (Eword x) b) [] j [])) (by
        rw [KacMoody.rep_whisk_gen k α b _ (Fword x).reverse (Eword x) [] [] (Gen.lcounit j) rfl,
          List.reverse_reverse]
        simp only [List.append_nil, List.nil_append]
        rfl)
    fun g => KacMoody.P_Zlcounit b (Fword x ++ []) [] j (Eword x ++ []) _
      (by simp only [List.append_nil, List.nil_append, List.reverse_nil, List.reverse_cons,
        KacMoody.Spanning.Fword_cons, KacMoody.Spanning.Eword_cons, List.append_assoc,
        List.cons_append]; exact List.append_nil _) g
  rw [KacMoody.ActionBridge.lowerCounitClass, Hom₂.whisker_mk, Hom₂.comp_mk]
  refine Eq.trans ?_ ((hl.mul h2).congr_mk (by simp) (by simp) _ (by simp [whisk_nil])).opEntry_eq
  exact ((h1.congr_mk (by simp) (by simp) hm (by simp [whisk_nil])).opEntry_eq).symm

/-- Nested caps send the generator of an element back to the element. -/
theorem evalHom_caps_lowerGen (x : List I) {b : X}
    (κ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) b
      ((Fword x).reverse ++ Eword x) [])
    (hκ : ∀ (a : X) (ur v : List (Letter I)) (hv : wordAct (act α) v a = b),
      ActsOn (capsP a ur v x : Module.End k (KacMoody.UFam k α
          (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) a))
        (ur.reverse ++ ((Fword x).reverse ++ Eword x) ++ v) (ur.reverse ++ v)
        (Hom₂.whisker ur.reverse v hv rfl (by simp) κ))
    (N : WeightModules hw P b) (L : WeightModules hw P (wordAct (act α) (Eword x) b))
    (hL : L.module = wordObj (model (action P lam) h).map (upWord x) N.module)
    (z : (wordObj (model (action P lam) h).map (upWord x) N.module : ModuleCat _))
    (z' : L.module) (hz : z' ≍ z)
    (m : (wordObj (model (action P lam) h).map ((Fword x).reverse ++ Eword x) N.module :
      ModuleCat _)) (hm : lowerGen hkill x L z' ≍ m) :
    (evalHom hkill N ((Fword x).reverse ++ Eword x) [] κ).hom m = upVal P lam h N.module x z := by
  induction x generalizing b with
  | nil =>
    obtain ⟨p, hp, rfl⟩ := Hom₂.exists_mk κ
    have h1 := hκ b [] [] (wordAct_nil b)
    rw [Hom₂.whisker_mk] at h1
    have e : Hom₂.mk (fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) p hp =
        Hom₂.one _ b [] := by
      refine ((h1.congr_mk (by simp) (by simp) hp (by simp [whisk_nil])).opEntry_eq).symm.trans ?_
      exact (actsOn_wordProj (act := act α) (reg := Gen.reg leftReg) (dom := Gen.dom leftDom)
        (cod := Gen.cod leftCod) ([] : List (Letter I))).opEntry_eq
    rw [e]
    exact (congrArg (fun φ => φ.hom m) (KacMoody.ActionBridge.evalHom_one hkill N [])).trans
      (eq_of_heq (hm.symm.trans hz))
  | cons j x ih =>
    obtain ⟨κ', -, hκ'⟩ := KacMoody.Spanning.exists_caps_cell (k := k) (α := α)
      (R := fun lam s t => coreRel k α P.Q lam s t ∪ extendedRel k α h c lam s t) C h
      hw.coroot_root x b
    rw [caps_cons j x b κ hκ κ' hκ', KacMoody.ActionBridge.evalHom_comp]
    let A := wordModule (Eword x) N
    let L₀ := wordModule [((1 : ℤˣ), j)] A
    have hA : wordObj (model (action P lam) h).map (Fword x).reverse A.module =
        wordObj (model (action P lam) h).map ((Fword x).reverse ++ Eword x) N.module :=
      (FunctorModel.wordObj_append _ _ _ _).symm
    have hB : wordObj (model (action P lam) h).map ((Fword (j :: x)).reverse ++ Eword (j :: x))
        N.module = wordObj (model (action P lam) h).map (Fword x).reverse
          (wordObj (model (action P lam) h).map [((-1 : ℤˣ), j)] L₀.module) := by
      rw [wordObj_reverse_cons, FunctorModel.wordObj_append]
      rfl
    obtain ⟨Lm, Lg, Lh⟩ := L
    change Lm = L₀.module at hL
    subst hL
    obtain rfl := eq_of_heq hz
    let φ := evalHom hkill A [((-1 : ℤˣ), j), (1, j)] []
      (KacMoody.ActionBridge.lowerCounitClass j (wordAct (act α) (Eword x) b))
    let n₁ : (wordObj (model (action P lam) h).map (Fword x).reverse
        (wordObj (model (action P lam) h).map [((-1 : ℤˣ), j)] L₀.module) : ModuleCat _) :=
      lowerGen hkill x (wordModule [((-1 : ℤˣ), j)] L₀) (lowerStep hkill j L₀ z')
    have hn : m ≍ n₁ := hm.symm.trans (eqToHom_apply_heq _ _)
    have h2 : (evalHom hkill N ((Fword (j :: x)).reverse ++ Eword (j :: x))
          ((Fword x).reverse ++ Eword x) (Hom₂.whisker (Fword x).reverse (Eword x) rfl (by simp)
            (by simp) (KacMoody.ActionBridge.lowerCounitClass j
              (wordAct (act α) (Eword x) b)))).hom m ≍
        ((model (action P lam) h).wordMap (Fword x).reverse φ).hom n₁ :=
      hom_apply_heq hB hA.symm (evalHom_whisker_heq hkill N _ _ rfl _ _ _ A rfl) hn
    let A' : WeightModules hw P
        (wordAct (act α) [((-1 : ℤˣ), j)] (wordAct (act α) [((1 : ℤˣ), j)]
          (wordAct (act α) (Eword x) b))) :=
      ⟨A.module, A.grade, by simpa [act] using A.isGraded⟩
    have h3 : ((model (action P lam) h).wordMap (Fword x).reverse φ).hom n₁ ≍
        lowerGen hkill x A (φ.hom (lowerStep hkill j L₀ z')) :=
      (heq_of_eq (lowerGen_map hkill x (N := wordModule [((-1 : ℤˣ), j)] L₀) (L := A')
        (by exact φ) (lowerStep hkill j L₀ z'))).trans
        (lowerGen_heq hkill x (y := wordAct (act α) [((-1 : ℤˣ), j)]
          (wordAct (act α) [((1 : ℤˣ), j)]
          (wordAct (act α) (Eword x) b))) (y' := wordAct (act α) (Eword x) b)
          (N := A') (N' := A) (by simp [act]) rfl HEq.rfl)
    exact ih κ' hκ' N A rfl (upVal P lam h A.module [j] z') (φ.hom (lowerStep hkill j L₀ z'))
      (heq_of_eq (evalHom_lowerCounit_lowerStep hkill j A z')) _ (h3.symm.trans h2.symm)

end Canon.Stendhal.Components

end

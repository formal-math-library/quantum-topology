/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.SheafHomComplex

/-!
# Evaluation into the double complex of homomorphisms

Let `φ, ψ : R ⟶ E` be maps of sheaves of rings with commuting images and let `I` be a complex of
`E`-modules with an endomorphism `σ` semilinear for an endomorphism of `E` exchanging `φ` and `ψ`.
Then a section `s` of `K` gives the cochain `z ↦ ± σ (z s)` on the complex of homomorphisms from
`K` to `I`, and this is a natural map of `K` to the double complex of homomorphisms.

## Main definitions

* `ClassicalLanglands.SheafHomComplex.evaluation`: the evaluation.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite CochainComplex LanglandsStatement

namespace ClassicalLanglands.SheafHomComplex

variable {T : TopCat.{u}} {R E : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}

/-- A signed map of sheaves of modules on a section. -/
theorem units_smul_app {M N : SheafOfModules.{u} R} (e : ℤˣ) (f : M ⟶ N) (V : (Opens T)ᵒᵖ)
    (t : M.val.obj V) : (e • f).val.app V t = e • f.val.app V t :=
  map_zsmul (AddMonoidHom.mk' (fun g : M ⟶ N => g.val.app V t) fun _ _ => rfl) (e : ℤ) f

variable {φ ψ : R ⟶ E} {τ : E ⟶ E} {I : CochainComplex (SheafOfModules.{u} E) ℤ}
  (σ : I ⟶ ((SheafOfModules.restrictScalars τ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
  {K L : CochainComplex (SheafOfModules.{u} R) ℤ}

/-- The twisted value of a cochain at a section, on an open inside both domains. -/
def pairing {W U V : Opens T} (hV : V ≤ W ⊓ U) {a p q : ℤ} (h : p + a = q)
    (z : Sections I K a φ W) (s : (K.X p).val.obj (op U)) : (I.X q).val.obj (op V) :=
  (σ.f q).val.app (op V) (restrictSection (I.X q) hV ((z.v p q h).val.app (op U) s))

section Pairing

variable {W U V : Opens T} (hV : V ≤ W ⊓ U) {a p q : ℤ} (h : p + a = q)

theorem pairing_add_left (z z' : Sections I K a φ W) (s : (K.X p).val.obj (op U)) :
    pairing σ hV h (z + z') s = pairing σ hV h z s + pairing σ hV h z' s := by
  refine (congrArg (fun t : (I.X q).val.obj (op (W ⊓ U)) =>
    (σ.f q).val.app (op V) (restrictSection (I.X q) hV t)) ?_).trans
      ((congrArg _ (map_add (restrictSection (I.X q) hV) _ _)).trans
        (((σ.f q).val.app (op V)).hom.map_add _ _))
  rw [HomComplex.Cochain.add_v]
  rfl

theorem pairing_add_right (z : Sections I K a φ W) (s s' : (K.X p).val.obj (op U)) :
    pairing σ hV h z (s + s') = pairing σ hV h z s + pairing σ hV h z s' :=
  (congrArg (fun t => (σ.f q).val.app (op V) (restrictSection (I.X q) hV t))
    (((z.v p q h).val.app (op U)).hom.map_add s s')).trans
    ((congrArg _ (map_add (restrictSection (I.X q) hV) _ _)).trans
      (((σ.f q).val.app (op V)).hom.map_add _ _))

theorem restrictSection_pairing {V' : Opens T} (hV' : V' ≤ V) (z : Sections I K a φ W)
    (s : (K.X p).val.obj (op U)) :
    restrictSection (I.X q) hV' (pairing σ hV h z s) = pairing σ (hV'.trans hV) h z s :=
  (restrictSection_app (σ.f q) hV' _).trans
    (congrArg ((σ.f q).val.app (op V')) (restrictSection_restrictSection (I.X q) hV' hV _))

theorem pairing_restrictCochain {W' : Opens T} (hW : W' ≤ W) (hV' : V ≤ W' ⊓ U)
    (z : Sections I K a φ W) (s : (K.X p).val.obj (op U)) :
    pairing σ hV' h (restrictCochain I K a hW z) s = pairing σ hV h z s := by
  refine congrArg ((σ.f q).val.app (op V)) ?_
  refine (congrArg (fun f : K.X p ⟶ (target φ I W').X q =>
    restrictSection (I.X q) hV' (f.val.app (op U) s)) (restrictCochain_v I K a hW z p q h)).trans ?_
  exact restrictSection_restrictSection (I.X q) hV' (inf_le_inf_right U hW) _

theorem pairing_restrictSection {U' : Opens T} (hU : U' ≤ U) (hV' : V ≤ W ⊓ U')
    (z : Sections I K a φ W) (s : (K.X p).val.obj (op U)) :
    pairing σ hV' h z (restrictSection (K.X p) hU s) = pairing σ hV h z s := by
  refine congrArg ((σ.f q).val.app (op V)) ?_
  refine (congrArg (restrictSection (I.X q) hV') (app_restrictSection (z.v p q h) hU s)).trans ?_
  exact restrictSection_restrictSection (I.X q) hV' (inf_le_inf_left W hU) _

variable (hcomm : ∀ U r s, φ.hom.app U r * ψ.hom.app U s = ψ.hom.app U s * φ.hom.app U r)

/-- The second action on a cochain becomes the first on its twisted values. -/
theorem pairing_smul_left (hψ : ψ ≫ τ = φ) (P : R.obj.obj (op W))
    (z : Sections I K a φ W) (s : (K.X p).val.obj (op U)) :
    pairing σ hV h (z.comp (HomComplex.Cochain.ofHom (targetAction hcomm I W P)) (add_zero a)) s =
      φ.hom.app (op V) (R.obj.map (homOfLE (hV.trans inf_le_left)).op P) •
        pairing σ hV h z s := by
  refine (congrArg (fun f : K.X p ⟶ (target φ I W).X q =>
    (σ.f q).val.app (op V) (restrictSection (I.X q) hV (f.val.app (op U) s)))
      (HomComplex.Cochain.comp_zero_cochain_v _ _ _ _ _)).trans ?_
  refine (congrArg ((σ.f q).val.app (op V))
    (map_smul_action (I.X q) hV _ ((z.v p q h).val.app (op U) s))).trans ?_
  refine (((σ.f q).val.app (op V)).hom.map_smul _ _).trans ?_
  refine congrArg (fun e : E.obj.obj (op V) => e • pairing σ hV h z s) ?_
  rw [← hψ]
  exact congrArg (fun x => τ.hom.app (op V) (ψ.hom.app (op V) x)) (map_map_operators _ hV P)

/-- The first action on a section becomes the second on the twisted values. -/
theorem pairing_smul_right (hφ : φ ≫ τ = ψ) (r : R.obj.obj (op U))
    (z : Sections I K a φ W) (s : (K.X p).val.obj (op U)) :
    pairing σ hV h z (r • s) =
      ψ.hom.app (op V) (R.obj.map (homOfLE (hV.trans inf_le_right)).op r) •
        pairing σ hV h z s := by
  refine (congrArg (fun t => (σ.f q).val.app (op V) (restrictSection (I.X q) hV t))
    (((z.v p q h).val.app (op U)).hom.map_smul r s)).trans ?_
  refine (congrArg ((σ.f q).val.app (op V))
    (map_smul_action (ψ := φ) (I.X q) hV _ ((z.v p q h).val.app (op U) s))).trans ?_
  refine (((σ.f q).val.app (op V)).hom.map_smul _ _).trans ?_
  refine congrArg (fun e : E.obj.obj (op V) => e • pairing σ hV h z s) ?_
  rw [← hφ]
  exact congrArg (fun x => τ.hom.app (op V) (φ.hom.app (op V) x)) (map_map_operators _ hV r)

/-- The twisted values of a differential. -/
theorem pairing_δ {p' q' : ℤ} (hp : p + 1 = p') (hq : q + 1 = q') (h' : p + (a + 1) = q')
    (h'' : p' + a = q') (z : Sections I K a φ W) (s : (K.X p).val.obj (op U)) :
    pairing σ hV h' (HomComplex.δ a (a + 1) z) s =
      (I.d q q').val.app (op V) (pairing σ hV h z s) +
        (a + 1).negOnePow • pairing σ hV h'' z ((K.d p p').val.app (op U) s) := by
  have e : (HomComplex.δ a (a + 1) z).v p q' h' =
      z.v p q h ≫ (target φ I W).d q q' + (a + 1).negOnePow • K.d p p' ≫ z.v p' q' h'' :=
    HomComplex.δ_v a (a + 1) rfl z p q' h' q p' (by omega) (by omega)
  let u : (I.X q).val.obj (op (W ⊓ U)) := (z.v p q h).val.app (op U) s
  let v : (I.X q').val.obj (op (W ⊓ U)) :=
    (z.v p' q' h'').val.app (op U) ((K.d p p').val.app (op U) s)
  let ev : (I.X q').val.obj (op (W ⊓ U)) →+ (I.X q').val.obj (op V) :=
    AddMonoidHom.mk' (fun t => (σ.f q').val.app (op V) (restrictSection (I.X q') hV t))
      fun t t' => (congrArg _ (map_add (restrictSection (I.X q') hV) t t')).trans
        (((σ.f q').val.app (op V)).hom.map_add _ _)
  refine (congrArg (fun f : K.X p ⟶ (target φ I W).X q' => ev (f.val.app (op U) s)) e).trans ?_
  let d : K.X p ⟶ (target φ I W).X q' := (a + 1).negOnePow • (K.d p p' ≫ z.v p' q' h'')
  let w : (I.X q').val.obj (op (W ⊓ U)) := d.val.app (op U) s
  change ev ((I.d q q').val.app (op (W ⊓ U)) u + w) = _
  have hw : w = (a + 1).negOnePow • v := units_smul_app _ _ _ s
  rw [hw]
  refine ((ev.map_add _ _).trans
    (congrArg (_ + ·) (map_zsmul ev ((a + 1).negOnePow : ℤ) v))).trans ?_
  refine congrArg (· + _) ?_
  refine (congrArg ((σ.f q').val.app (op V)) (restrictSection_app (I.d q q') hV u)).trans ?_
  exact (congrArg (fun f : I.X q ⟶ (SheafOfModules.restrictScalars τ).obj (I.X q') =>
    f.val.app (op V) (restrictSection (I.X q) hV u)) (σ.comm q q')).symm

theorem map_smul_pairing (hψ : ψ ≫ τ = φ) (r : R.obj.obj (op W)) (hV : V ≤ W ⊓ U)
    (z : Sections I K a φ W) (s : (K.X p).val.obj (op U)) :
    pairing σ hV h ((show (cochainSheaf hcomm I K a).val.obj (op W) from r •
        (show (cochainSheaf hcomm I K a).val.obj (op W) from z)) : Sections I K a φ W) s =
      φ.hom.app (op V) (R.obj.map (homOfLE (hV.trans inf_le_left)).op r) •
        pairing σ hV h z s :=
  pairing_smul_left σ hV h hcomm hψ r z s

end Pairing

section Component

variable (hcomm : ∀ U r s, φ.hom.app U r * ψ.hom.app U s = ψ.hom.app U s * φ.hom.app U r)
  (hφ : φ ≫ τ = ψ) (hψ : ψ ≫ τ = φ)

/-- Evaluation at a section, as a map out of the cochains of degree `a`. -/
def evalHom (a p q : ℤ) (h : p + a = q) (U : Opens T) (s : (K.X p).val.obj (op U)) :
    cochainSheaf hcomm I K a ⟶ (target φ I U).X q :=
  ⟨PresheafOfModules.homMk
    { app := fun W => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun z : Sections I K a φ W.unop =>
          (pairing σ (le_inf inf_le_right inf_le_left) h z s :
            (I.X q).val.obj (op (U ⊓ W.unop))))
        fun z z' => pairing_add_left σ _ h z z' s)
      naturality := fun W W' i => AddCommGrpCat.hom_ext (AddMonoidHom.ext
        fun z : Sections I K a φ W.unop =>
          (pairing_restrictCochain σ
            (le_inf (inf_le_right.trans i.unop.le) inf_le_left) h i.unop.le
            (le_inf inf_le_right inf_le_left) z s).trans
            (restrictSection_pairing σ (le_inf inf_le_right inf_le_left) h
              (inf_le_inf_left U i.unop.le) z s).symm) }
    fun W r (z : Sections I K a φ W.unop) =>
      map_smul_pairing σ h hcomm hψ r (le_inf inf_le_right inf_le_left) z s⟩

theorem evalHom_apply {a p q : ℤ} (h : p + a = q) (U : Opens T) (s : (K.X p).val.obj (op U))
    (W : (Opens T)ᵒᵖ) (z : Sections I K a φ W.unop) :
    ((evalHom σ hcomm hψ a p q h U s).val.app W z : (I.X q).val.obj (op (U ⊓ W.unop))) =
      pairing σ (le_inf inf_le_right inf_le_left) h z s :=
  rfl

/-- Evaluation at a section of degree `p`, as a cochain of degree `p`. -/
def evaluationCochain (p : ℤ) (U : Opens T) (s : (K.X p).val.obj (op U)) :
    Sections I (complex hcomm I K) p φ U :=
  HomComplex.Cochain.mk fun a q h =>
    (p * a).negOnePow • evalHom σ hcomm hψ a p q (by omega) U s

theorem evaluationCochain_v (p : ℤ) (U : Opens T) (s : (K.X p).val.obj (op U)) (a q : ℤ)
    (h : a + p = q) : (evaluationCochain σ hcomm hψ p U s).v a q h =
      (p * a).negOnePow • evalHom σ hcomm hψ a p q (by omega) U s :=
  HomComplex.Cochain.mk_v _ a q h

theorem evalHom_add (a p q : ℤ) (h : p + a = q) (U : Opens T) (s s' : (K.X p).val.obj (op U)) :
    evalHom σ hcomm hψ a p q h U (s + s') =
      evalHom σ hcomm hψ a p q h U s + evalHom σ hcomm hψ a p q h U s' :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext
    (LinearMap.ext fun z : Sections I K a φ W.unop => pairing_add_right σ _ h z s s'))

include hφ in
theorem evalHom_smul (a p q : ℤ) (h : p + a = q) (U : Opens T) (r : R.obj.obj (op U))
    (s : (K.X p).val.obj (op U)) :
    evalHom σ hcomm hψ a p q h U (r • s) =
      evalHom σ hcomm hψ a p q h U s ≫ (targetAction hcomm I U r).f q :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext
    (LinearMap.ext fun z : Sections I K a φ W.unop => pairing_smul_right σ _ h hφ r z s))

theorem evalHom_restrict (a p q : ℤ) (h : p + a = q) {U U' : Opens T} (hU : U' ≤ U)
    (s : (K.X p).val.obj (op U)) :
    evalHom σ hcomm hψ a p q h U' (restrictSection (K.X p) hU s) =
      evalHom σ hcomm hψ a p q h U s ≫ (targetRestrict φ I hU).f q :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext
    (LinearMap.ext fun z : Sections I K a φ W.unop =>
      (pairing_restrictSection σ (le_inf inf_le_right (inf_le_left.trans hU)) h hU
        (le_inf inf_le_right inf_le_left) z s).trans
        (restrictSection_pairing σ (le_inf inf_le_right inf_le_left) h
          (inf_le_inf_right W.unop hU) z s).symm))

/-- The evaluation in one degree. -/
def evaluationX (hφ : φ ≫ τ = ψ) (K : CochainComplex (SheafOfModules.{u} R) ℤ) (p : ℤ) :
    K.X p ⟶ (complex hcomm I (complex hcomm I K)).X p :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun s : (K.X p).val.obj (op U.unop) => evaluationCochain σ hcomm hψ p U.unop s)
        fun s s' => HomComplex.Cochain.ext _ _ fun a q h => by
          refine Eq.trans ?_ (HomComplex.Cochain.add_v (evaluationCochain σ hcomm hψ p U.unop s)
            (evaluationCochain σ hcomm hψ p U.unop s') a q h).symm
          rw [evaluationCochain_v, evaluationCochain_v, evaluationCochain_v]
          exact (congrArg ((p * a).negOnePow • ·) (evalHom_add σ hcomm hψ a p q (by omega) _ s s')
            ).trans (smul_add _ _ _))
      naturality := fun U U' i => AddCommGrpCat.hom_ext (AddMonoidHom.ext
        fun s : (K.X p).val.obj (op U.unop) => HomComplex.Cochain.ext _ _ fun a q h => by
          refine (evaluationCochain_v σ hcomm hψ p U'.unop
            (restrictSection (K.X p) i.unop.le s) a q h).trans ?_
          refine Eq.trans ?_ (restrictCochain_v I (complex hcomm I K) p i.unop.le
            (evaluationCochain σ hcomm hψ p U.unop s) a q h).symm
          rw [evaluationCochain_v]
          exact (congrArg ((p * a).negOnePow • ·)
            (evalHom_restrict σ hcomm hψ a p q (by omega) i.unop.le s)).trans
              (Linear.units_smul_comp _ _ _).symm) }
    fun U r (s : (K.X p).val.obj (op U.unop)) => HomComplex.Cochain.ext _ _ fun a q h => by
      refine (evaluationCochain_v σ hcomm hψ p U.unop (r • s) a q h).trans ?_
      refine Eq.trans ?_ (HomComplex.Cochain.comp_zero_cochain_v
        (evaluationCochain σ hcomm hψ p U.unop s) _ a q h).symm
      rw [evaluationCochain_v, HomComplex.Cochain.ofHom_v]
      exact (congrArg ((p * a).negOnePow • ·)
        (evalHom_smul σ hcomm hφ hψ a p q (by omega) U.unop r s)).trans
          (Linear.units_smul_comp _ _ _).symm⟩

theorem evaluationX_apply (p : ℤ) (U : (Opens T)ᵒᵖ) (s : (K.X p).val.obj (op U.unop)) :
    (evaluationX σ hcomm hψ hφ K p).val.app U s = evaluationCochain σ hcomm hψ p U.unop s :=
  rfl

theorem negOnePow_mul_succ (p a : ℤ) :
    (p * (a + 1)).negOnePow = (p * a).negOnePow * p.negOnePow := by
  rw [mul_add, mul_one, Int.negOnePow_add]

/-- The differential of an evaluation cochain is the evaluation at the differential. -/
theorem δ_evaluationCochain (p p' : ℤ) (hp : p + 1 = p') (U : Opens T)
    (s : (K.X p).val.obj (op U)) :
    HomComplex.δ p p' (evaluationCochain σ hcomm hψ p U s) =
      evaluationCochain σ hcomm hψ p' U ((K.d p p').val.app (op U) s) := by
  subst hp
  refine HomComplex.Cochain.ext _ _ fun a q' h => ?_
  rw [HomComplex.δ_v p (p + 1) rfl _ a q' h (a + p) (a + 1) (by omega) rfl, evaluationCochain_v,
    evaluationCochain_v, evaluationCochain_v]
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext
    (LinearMap.ext fun z : Sections I K a φ W.unop => ?_))
  let hV : U ⊓ W.unop ≤ W.unop ⊓ U := le_inf inf_le_right inf_le_left
  let A : (I.X q').val.obj (op (U ⊓ W.unop)) :=
    (I.d (a + p) q').val.app (op (U ⊓ W.unop)) (pairing σ hV (by omega) z s)
  let B : (I.X q').val.obj (op (U ⊓ W.unop)) :=
    pairing σ hV (show p + 1 + a = q' by omega) z ((K.d p (p + 1)).val.app (op U) s)
  let D : (I.X q').val.obj (op (U ⊓ W.unop)) :=
    pairing σ hV (show p + (a + 1) = q' by omega) (HomComplex.δ a (a + 1) z) s
  have hD : D = A + (a + 1).negOnePow • B :=
    pairing_δ σ hV (by omega) rfl (by omega) (by omega) (by omega) z s
  have hA : (I.d (a + p) q').val.app (op (U ⊓ W.unop))
      ((p * a).negOnePow • pairing σ hV (show p + a = a + p by omega) z s) =
      (p * a).negOnePow • A := by
    rw [Units.smul_def, Units.smul_def, map_zsmul]
  let f₁ : cochainSheaf hcomm I K a ⟶ (target φ I U).X (a + p) :=
    evalHom σ hcomm hψ a p (a + p) (by omega) U s
  let f₂ : cochainSheaf hcomm I K (a + 1) ⟶ (target φ I U).X q' :=
    evalHom σ hcomm hψ (a + 1) p q' (by omega) U s
  let f₃ : cochainSheaf hcomm I K a ⟶ (target φ I U).X q' :=
    evalHom σ hcomm hψ a (p + 1) q' (by omega) U ((K.d p (p + 1)).val.app (op U) s)
  let f₄ : cochainSheaf hcomm I K a ⟶ (target φ I U).X q' :=
    differential hcomm I K a (a + 1) ≫ ((p * (a + 1)).negOnePow • f₂)
  have e₁ : ((p * a).negOnePow • f₁).val.app W z =
      ((p * a).negOnePow • pairing σ hV (show p + a = a + p by omega) z s :
        (I.X (a + p)).val.obj (op (U ⊓ W.unop))) := units_smul_app _ f₁ W z
  have e₂ : (((p + 1).negOnePow • f₄).val.app W z : (I.X q').val.obj (op (U ⊓ W.unop))) =
      (p + 1).negOnePow • (p * (a + 1)).negOnePow • D :=
    (units_smul_app _ f₄ W z).trans (congrArg ((p + 1).negOnePow • ·)
      (units_smul_app _ f₂ W ((differential hcomm I K a (a + 1)).val.app W z)))
  have e₃ : ((((p + 1) * a).negOnePow • f₃).val.app W z : (I.X q').val.obj (op (U ⊓ W.unop))) =
      ((p + 1) * a).negOnePow • B := units_smul_app _ f₃ W z
  refine Eq.trans ?_ e₃.symm
  refine (congrArg₂ (fun (x : (I.X (a + p)).val.obj (op (U ⊓ W.unop)))
    (y : (I.X q').val.obj (op (U ⊓ W.unop))) =>
      (I.d (a + p) q').val.app (op (U ⊓ W.unop)) x + y) e₁ e₂).trans ?_
  rw [hA, hD, negOnePow_mul_succ, add_mul p 1 a, one_mul, Int.negOnePow_add, Int.negOnePow_add,
    Int.negOnePow_add, Int.negOnePow_one]
  rcases Int.units_eq_one_or p.negOnePow with h₁ | h₁ <;>
    rcases Int.units_eq_one_or a.negOnePow with h₂ | h₂ <;>
    rcases Int.units_eq_one_or (p * a).negOnePow with h₃ | h₃ <;>
    simp [h₁, h₂, h₃]

/-- The evaluation into the double complex of homomorphisms. -/
def evaluation (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    K ⟶ complex hcomm I (complex hcomm I K) where
  f p := evaluationX σ hcomm hψ hφ K p
  comm' p p' hp := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
    (LinearMap.ext fun s : (K.X p).val.obj (op U.unop) =>
      δ_evaluationCochain σ hcomm hψ p p' hp U.unop s))

/-- The evaluation is natural. -/
theorem evaluation_naturality (f : K ⟶ L) :
    f ≫ evaluation σ hcomm hφ hψ L =
      evaluation σ hcomm hφ hψ K ≫ complexMap hcomm I (complexMap hcomm I f) := by
  refine HomologicalComplex.hom_ext _ _ fun p => SheafOfModules.hom_ext
    (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext
      fun s : (K.X p).val.obj (op U.unop) => HomComplex.Cochain.ext _ _ fun a q h => ?_))
  refine (evaluationCochain_v σ hcomm hψ p U.unop ((f.f p).val.app U s) a q h).trans ?_
  refine Eq.trans ?_ (HomComplex.Cochain.zero_cochain_comp_v
    (HomComplex.Cochain.ofHom (complexMap hcomm I f)) (evaluationCochain σ hcomm hψ p U.unop s)
    a q h).symm
  rw [HomComplex.Cochain.ofHom_v, evaluationCochain_v]
  refine Eq.trans ?_ (Linear.comp_units_smul _ _ _).symm
  refine congrArg ((p * a).negOnePow • ·) ?_
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext
    (LinearMap.ext fun z : Sections I L a φ W.unop => ?_))
  have e : f.f p ≫ z.v p q (by omega) =
      ((HomComplex.Cochain.ofHom f).comp z (zero_add a)).v p q (by omega) :=
    ((HomComplex.Cochain.zero_cochain_comp_v (HomComplex.Cochain.ofHom f) z p q
      (by omega)).trans (congrArg (· ≫ _) (HomComplex.Cochain.ofHom_v f p))).symm
  exact congrArg (fun g : K.X p ⟶ (target φ I W.unop).X q => (σ.f q).val.app _
    (restrictSection (I.X q) (le_inf inf_le_right inf_le_left :
      U.unop ⊓ W.unop ≤ W.unop ⊓ U.unop) (g.val.app U s))) e

end Component

variable (I) (hcomm : ∀ U r s, φ.hom.app U r * ψ.hom.app U s = ψ.hom.app U s * φ.hom.app U r)

/-- The evaluation as a natural transformation from the identity to the double complex of
homomorphisms. -/
def evaluationNatTrans (hφ : φ ≫ τ = ψ) (hψ : ψ ≫ τ = φ) :
    𝟭 _ ⟶ (functor hcomm I).rightOp ⋙ functor hcomm I where
  app K := evaluation σ hcomm hφ hψ K
  naturality _ _ f := evaluation_naturality σ hcomm hφ hψ f

end ClassicalLanglands.SheafHomComplex

end

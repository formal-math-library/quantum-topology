/-
Tests of extension of scalars and of isomorphisms of prefactorization algebras.
-/
import Canon.FieldTheory.BV.QuantumObservables.Statements.ScalarExtension
import Canon.FieldTheory.Prefactorization.Sanity
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.DualNumber

/-!
# Sanity checks for the extension of scalars of prefactorization algebras

Isomorphisms respect extension maps, products and the unit.  The canonical map of an extension of
scalars is universal and respects all structure maps.  Modulo `ħ` it is onto and kills the multiples
of `ħ`.  The Koszul algebra of an element `c`, with a generator `ε` of degree `-1` and `d ε = c`,
extends to that of the image of `c`, so its differential vanishes modulo `ħ` if `c = ħ`.
-/

namespace FurtherNotions.PrefactorizationAlgebra.Sanity

open CategoryTheory TopologicalSpace TensorProduct TrivSqZeroExt
open _root_.PrefactorizationAlgebra (SubmoduleData)
open scoped ChangeOfRings

noncomputable section

universe v s u w t

section Isomorphisms

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X]
  {F G H : PrefactorizationAlgebra.{v} R X}

/-- Isomorphisms take extension maps to extension maps. -/
theorem app_extend (e : Iso F G) {U V : Opens X} (h : U ≤ V) (p : ℤ) (a : (F.obj U).X p) :
    (e.app V).hom.f p ((F.extend h).f p a) = (G.extend h).f p ((e.app U).hom.f p a) := by
  have hd : Pairwise fun _ _ : Fin 1 => Disjoint U U := fun i j hij =>
    (hij (Subsingleton.elim i j)).elim
  have hF := PrefactorizationAlgebra.Sanity.prod_single F (U := fun _ => U) (W := V) (fun _ => h)
    hd (p := fun _ => p) (by simp) fun _ => a
  have hG := PrefactorizationAlgebra.Sanity.prod_single G (U := fun _ => U) (W := V) (fun _ => h)
    hd (p := fun _ => p) (by simp) fun _ => (e.app U).hom.f p a
  rw [← hF, e.app_prod, hG]

/-- Isomorphisms take products of two disjoint open subsets to such products. -/
theorem app_mul (e : Iso F G) {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V)
    {p q r : ℤ} (hr : p + q = r) (a : (F.obj U).X p) (b : (F.obj V).X q) :
    (e.app W).hom.f r (F.mul hU hV h hr a b) =
      G.mul hU hV h hr ((e.app U).hom.f p a) ((e.app V).hom.f q b) := by
  let K : Fin 2 → Opens X := Fin.cases U fun _ => V
  let n : Fin 2 → ℤ := Fin.cases p fun _ => q
  have hK : ∀ i, K i ≤ W := Fin.cases hU fun _ => hV
  have hd : Pairwise fun i j => Disjoint (K i) (K j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    exacts [(hij rfl).elim, h, h.symm, (hij rfl).elim]
  have hn : ∑ i, n i = r := (Fin.sum_univ_two n).trans hr
  let x : ∀ i, (F.obj (K i)).X (n i) := Fin.cases a fun _ => b
  have hF := PrefactorizationAlgebra.Sanity.prod_pair F hK hd hn hr x
  have hG := PrefactorizationAlgebra.Sanity.prod_pair G hK hd hn hr fun i =>
    (e.app (K i)).hom.f (n i) (x i)
  exact (congrArg ((e.app W).hom.f r) hF).symm.trans ((e.app_prod K hK hd hn x).trans hG)

/-- Isomorphisms take the unit to the unit. -/
theorem app_one (e : Iso F G) : (e.app ⊥).hom.f 0 F.one = G.one := by
  have hF := e.app_prod (k := 0) Fin.elim0 (W := ⊥) (fun i => i.elim0) (fun i => i.elim0)
    (p := Fin.elim0) (r := 0) (by simp) fun i => i.elim0
  simpa [PrefactorizationAlgebra.prod, F.extend_refl, G.extend_refl] using hF

/-- Isomorphisms can be inverted. -/
theorem nonempty_iso_symm (e : Iso F G) : Nonempty (Iso G F) :=
  ⟨{ app := fun U => (e.app U).symm
     app_prod := @fun _ U W hU h p r hr a => by
      have hv : ∀ i, (e.app (U i)).hom.f (p i) ((e.app (U i)).inv.f (p i) (a i)) = a i := fun i =>
        congrArg (fun f => f.f (p i) (a i)) (e.app (U i)).inv_hom_id
      have hw : ∀ b, (e.app W).inv.f r ((e.app W).hom.f r b) = b := fun b =>
        congrArg (fun f => f.f r b) (e.app W).hom_inv_id
      have := e.app_prod U hU h hr fun i => (e.app (U i)).inv.f (p i) (a i)
      simp only [hv] at this
      exact (congrArg ((e.app W).inv.f r) this.symm).trans (hw _) }⟩

/-- Isomorphisms can be composed. -/
theorem nonempty_iso_trans (e : Iso F G) (e' : Iso G H) : Nonempty (Iso F H) :=
  ⟨{ app := fun U => e.app U ≪≫ e'.app U
     app_prod := @fun _ U W hU h _ r hr a =>
      (congrArg ((e'.app W).hom.f r) (e.app_prod U hU h hr a)).trans (e'.app_prod U hU h hr _) }⟩

end Isomorphisms

section Canonical

variable {R : Type u} [CommRing R] {S : Type s} [CommRing S] {X : Type w} [TopologicalSpace X]
  (φ : R →+* S) (F : PrefactorizationAlgebra.{v} R X)

/-- The canonical map commutes with differentials. -/
theorem toScalarExtension_d (U : Opens X) (p q : ℤ) (a : (F.obj U).X p) :
    ((scalarExtension φ F).obj U).d p q (toScalarExtension φ F U p a) =
      toScalarExtension φ F U q ((F.obj U).d p q a) :=
  rfl

/-- The canonical map commutes with extension maps. -/
theorem toScalarExtension_extend {U V : Opens X} (h : U ≤ V) (p : ℤ) (a : (F.obj U).X p) :
    ((scalarExtension φ F).extend h).f p (toScalarExtension φ F U p a) =
      toScalarExtension φ F V p ((F.extend h).f p a) :=
  rfl

/-- The canonical map commutes with products. -/
theorem toScalarExtension_mul {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V)
    {p q r : ℤ} (hr : p + q = r) (a : (F.obj U).X p) (b : (F.obj V).X q) :
    (scalarExtension φ F).mul hU hV h hr (toScalarExtension φ F U p a)
      (toScalarExtension φ F V q b) = toScalarExtension φ F W r (F.mul hU hV h hr a b) :=
  (extendBilinear_tmul (F.mul hU hV h hr) 1 1 a b).trans
    (congrArg (· ⊗ₜ[R,φ] F.mul hU hV h hr a b) (mul_one (1 : S)))

/-- The canonical map takes the unit to the unit. -/
theorem toScalarExtension_one : toScalarExtension φ F ⊥ 0 F.one = (scalarExtension φ F).one :=
  rfl

/-- The canonical map is linear along the ring homomorphism. -/
def canonicalMap (U : Opens X) (p : ℤ) :
    (F.obj U).X p →ₛₗ[φ] ((scalarExtension φ F).obj U).X p where
  toFun := toScalarExtension φ F U p
  map_add' a b := letI := φ.toAlgebra; tmul_add (1 : S) a b
  map_smul' c a := by
    let := φ.toAlgebra
    show (1 : S) ⊗ₜ[R] (c • a) = (φ c • (1 : S)) ⊗ₜ[R] a
    rw [tmul_smul, smul_tmul', Algebra.smul_def]
    rfl

/-- The values have the universal property of the extension of scalars: every map that is linear
along `φ` factors uniquely through a linear map. -/
theorem existsUnique_linearMap (U : Opens X) (p : ℤ) {N : Type*} [AddCommGroup N] [Module S N]
    (ρ : (F.obj U).X p →ₛₗ[φ] N) :
    ∃! f : ((scalarExtension φ F).obj U).X p →ₗ[S] N,
      ∀ a, f (toScalarExtension φ F U p a) = ρ a := by
  let := φ.toAlgebra
  let := Module.compHom N φ
  have : IsScalarTower R S N := ⟨fun r s n => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  let f : (F.obj U).X p →ₗ[R] N := { ρ with map_smul' := map_smulₛₗ ρ }
  have hf : ∀ a, f.liftBaseChange S (1 ⊗ₜ a) = ρ a := fun a => one_smul S (ρ a)
  exact ⟨f.liftBaseChange S, hf, fun g hg => extendScalars_ext fun a => (hg a).trans (hf a).symm⟩

variable {φ F}

/-- Linear equivalences of the values that respect the structure maps on the elements `1 ⊗ a`
identify an extension of scalars. -/
theorem nonempty_iso_of_equiv {G : PrefactorizationAlgebra.{max v s} S X}
    (f : ∀ U p, ((scalarExtension φ F).obj U).X p ≃ₗ[S] (G.obj U).X p)
    (hd : ∀ U p q, p + 1 = q → ∀ a, f U q (toScalarExtension φ F U q ((F.obj U).d p q a)) =
      (G.obj U).d p q (f U p (toScalarExtension φ F U p a)))
    (hm : ∀ {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ}
      (hr : p + q = r) a b, f W r (toScalarExtension φ F W r (F.mul hU hV h hr a b)) =
        G.mul hU hV h hr (f U p (toScalarExtension φ F U p a))
          (f V q (toScalarExtension φ F V q b)))
    (h1 : f ⊥ 0 (toScalarExtension φ F ⊥ 0 F.one) = G.one) :
    Nonempty (Iso (scalarExtension φ F) G) := by
  refine ⟨.ofMul (fun U => HomologicalComplex.Hom.isoOfComponents (fun p => (f U p).toModuleIso)
      fun p q hpq => ?_) (fun {U V W} hU hV h {p q r} hr a b => ?_) h1⟩
  · exact ModuleCat.hom_ext (extendScalars_ext fun a => (hd U p q hpq a).symm)
  · exact LinearMap.congr_fun₂
      (f := ((scalarExtension φ F).mul hU hV h hr).compr₂ (f W r).toLinearMap)
      (g := (G.mul hU hV h hr).compl₁₂ (f U p).toLinearMap (f V q).toLinearMap)
      (extendScalars_ext fun a => extendScalars_ext fun b =>
        (congrArg (f W r) (toScalarExtension_mul φ F hU hV h hr a b)).trans
          (hm hU hV h hr a b)) a b

/-- The extension of scalars along the identity changes nothing. -/
theorem nonempty_iso_id (F : PrefactorizationAlgebra.{max v u} R X) :
    Nonempty (Iso (scalarExtension (RingHom.id R) F) F) := by
  choose f hf using fun U p => (existsUnique_linearMap (RingHom.id R) F U p LinearMap.id).exists
  refine nonempty_iso_of_equiv (φ := RingHom.id R) (F := F) (G := F)
    (fun U p => LinearEquiv.ofLinearMap (f U p) (canonicalMap (RingHom.id R) F U p)
      (LinearMap.ext (hf U p)) (extendScalars_ext fun a => ?_))
    (fun U p q _ a => ?_) (fun {U V W} hU hV h {p q r} hr a b => ?_) (hf _ _ _)
  · exact congrArg (toScalarExtension (RingHom.id R) F U p) (hf U p a)
  · exact (hf _ _ _).trans (congrArg ((F.obj U).d p q) (hf U p a).symm)
  · exact (hf _ _ _).trans (congrArg₂ (fun a b => F.mul hU hV h hr a b) (hf U p a).symm
      (hf V q b).symm)

/-- Extension of scalars in two steps is extension of scalars along the composite. -/
theorem nonempty_iso_comp {T : Type t} [CommRing T] (ψ : S →+* T)
    (F : PrefactorizationAlgebra.{max v s t} R X) :
    Nonempty (Iso (scalarExtension (ψ.comp φ) F) (scalarExtension ψ (scalarExtension φ F))) := by
  let := φ.toAlgebra
  let := ψ.toAlgebra
  let := (ψ.comp φ).toAlgebra
  have : IsScalarTower R S T := .of_algebraMap_eq fun _ => rfl
  let G := scalarExtension ψ (scalarExtension φ F)
  let f := fun U p => (AlgebraTensorModule.cancelBaseChange R S T T ((F.obj U).X p)).symm
  have hf : ∀ U p a, f U p (1 ⊗ₜ a) = 1 ⊗ₜ (1 ⊗ₜ a) := fun U p a => by simp [f]
  refine nonempty_iso_of_equiv (φ := ψ.comp φ) (F := F) (G := G) f (fun U p q _ a => ?_)
    (fun {U V W} hU hV h {p q r} hr a b => ?_) (hf _ _ _)
  · exact (hf _ _ _).trans (congrArg ((G.obj U).d p q) (hf U p a).symm)
  · refine (hf _ _ _).trans (Eq.trans ?_ (congrArg₂ (fun a b => G.mul hU hV h hr a b)
      (hf U p a).symm (hf V q b).symm))
    refine Eq.trans ?_ (toScalarExtension_mul ψ (scalarExtension φ F) hU hV h hr _ _).symm
    exact congrArg (toScalarExtension ψ (scalarExtension φ F) W r)
      (toScalarExtension_mul φ F hU hV h hr a b).symm

end Canonical

section Reduction

variable {K : Type u} [CommRing K] {X : Type w} [TopologicalSpace X]
  (F : PrefactorizationAlgebra.{v} (PowerSeries K) X) (U : Opens X) (p : ℤ)

/-- The canonical map to the reduction modulo `ħ` is onto. -/
theorem toScalarExtension_surjective :
    Function.Surjective (toScalarExtension PowerSeries.constantCoeff F U p) := fun x => by
  let := (PowerSeries.constantCoeff (R := K)).toAlgebra
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, tmul_zero _ _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, tmul_add _ _ _⟩
  | tmul s a =>
    let t : K := s
    exact ⟨PowerSeries.C t • a, (map_smulₛₗ (canonicalMap _ F U p) _ a).trans
      (congrArg (· ⊗ₜ[PowerSeries K,PowerSeries.constantCoeff] a)
        ((mul_one (PowerSeries.constantCoeff (PowerSeries.C t))).trans
          (PowerSeries.constantCoeff_C t)))⟩

/-- The reduction modulo `ħ` kills the multiples of `ħ` and nothing else. -/
theorem toScalarExtension_eq_zero_iff (a : (F.obj U).X p) :
    toScalarExtension PowerSeries.constantCoeff F U p a = 0 ↔
      ∃ b, a = (PowerSeries.X : PowerSeries K) • b := by
  constructor
  · intro h
    let L : Submodule (PowerSeries K) ((F.obj U).X p) :=
      LinearMap.range (LinearMap.lsmul (PowerSeries K) ((F.obj U).X p) PowerSeries.X)
    let := Module.compHom (((F.obj U).X p) ⧸ L) (PowerSeries.C (R := K))
    let ρ : (F.obj U).X p →ₛₗ[PowerSeries.constantCoeff (R := K)] (((F.obj U).X p) ⧸ L) :=
      { toFun := L.mkQ
        map_add' := map_add _
        map_smul' := fun c a => (Submodule.Quotient.eq L).2
          ⟨PowerSeries.mk (fun n => PowerSeries.coeff (n + 1) c) • a, by
            rw [LinearMap.lsmul_apply, smul_smul]
            nth_rw 2 [PowerSeries.eq_X_mul_shift_add_const c]
            rw [add_smul]
            exact (add_sub_cancel_right _ _).symm⟩ }
    obtain ⟨f, hf, -⟩ := existsUnique_linearMap _ F U p ρ
    obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero L).1
      ((hf a).symm.trans ((congrArg f h).trans (map_zero f)))
    exact ⟨b, hb.symm⟩
  · rintro ⟨b, rfl⟩
    refine (map_smulₛₗ (canonicalMap _ F U p) _ b).trans ?_
    rw [PowerSeries.constantCoeff_X, zero_smul]

end Reduction

section Koszul

variable (R : Type u) [CommRing R] (X : Type w) [TopologicalSpace X] {A : Type u} [CommRing A]
  [Algebra R A]

/-- The elements `a + b ε` of degree `p`, where `ε` has degree `-1`. -/
def koszulSubmodule (A : Type u) [CommRing A] [Algebra R A] (p : ℤ) :
    Submodule R (DualNumber A) where
  carrier := {x | (p ≠ 0 → x.fst = 0) ∧ (p ≠ -1 → x.snd = 0)}
  add_mem' := fun {x y} hx hy =>
    ⟨fun h => by simp [hx.1 h, hy.1 h], fun h => by simp [hx.2 h, hy.2 h]⟩
  zero_mem' := by simp
  smul_mem' := fun r x hx => ⟨fun h => by simp [hx.1 h], fun h => by simp [hx.2 h]⟩

variable {R}

theorem koszul_cases {p : ℤ} {x : DualNumber A} (h : x ∈ koszulSubmodule R A p) :
    (p = 0 ∧ x = inl x.fst) ∨ (p = -1 ∧ x = inr x.snd) ∨ x = 0 := by
  by_cases h0 : p = 0
  · exact Or.inl ⟨h0, TrivSqZeroExt.ext rfl (h.2 (by omega))⟩
  by_cases h1 : p = -1
  · exact Or.inr (Or.inl ⟨h1, TrivSqZeroExt.ext (h.1 h0) rfl⟩)
  · exact Or.inr (Or.inr (TrivSqZeroExt.ext (h.1 h0) (h.2 h1)))

variable (R)

/-- The Koszul algebra of an element `c` of a commutative algebra `A`, on every open subset: it is
`A ⊕ A ε` with `ε` in degree `-1` and `d ε = c`. -/
def koszulData (c : A) : SubmoduleData R X where
  E := DualNumber A
  S _ p := koszulSubmodule R A p
  δ := { toFun := fun x => inl (c * x.snd)
         map_add' := fun x y => by simp [mul_add]
         map_smul' := fun r x => by simp }
  m := LinearMap.mul R (DualNumber A)
  one := 1
  mono _ _ := le_rfl
  δ_mem {U p q} hpq {x} hx := by
    subst hpq
    rcases koszul_cases hx with ⟨rfl, ex⟩ | ⟨rfl, ex⟩ | ex <;>
      (rw [ex]; simp [koszulSubmodule])
  δ_δ {U p x} _ := by simp
  m_mem {U V W} _ _ _ {p q r} hpq {x y} hx hy := by
    subst hpq
    rcases koszul_cases hx with ⟨rfl, ex⟩ | ⟨rfl, ex⟩ | ex <;>
      rcases koszul_cases hy with ⟨rfl, ey⟩ | ⟨rfl, ey⟩ | ey <;>
        (rw [ex, ey]; simp [koszulSubmodule])
  one_mem := by simp [koszulSubmodule]
  leibniz {U V} _ {p q x y} hx hy := by
    rcases koszul_cases hx with ⟨rfl, ex⟩ | ⟨rfl, ex⟩ | ex <;>
      rcases koszul_cases hy with ⟨rfl, ey⟩ | ⟨rfl, ey⟩ | ey <;>
      (rw [ex, ey]; ext <;> simp [Int.negOnePow] <;> ring)
  comm {U V} _ {p q x y} hx hy := by
    rcases koszul_cases hx with ⟨rfl, ex⟩ | ⟨rfl, ex⟩ | ex <;>
      rcases koszul_cases hy with ⟨rfl, ey⟩ | ⟨rfl, ey⟩ | ey <;>
      (rw [ex, ey]; ext <;> simp [Int.negOnePow] <;> ring)
  assoc {U V W} _ _ _ {p q r x y z} _ _ _ := mul_assoc x y z
  one_m {U p x} _ := one_mul x

/-- The prefactorization algebra of an element of a commutative algebra. -/
def koszul (c : A) : PrefactorizationAlgebra R X := (koszulData R X c).algebra

variable {R X}

/-- The isomorphism of complexes of a linear equivalence of the ambient modules. -/
def complexIso {D D' : SubmoduleData R X} (f : D.E ≃ₗ[R] D'.E)
    (hS : ∀ U p x, f x ∈ D'.S U p ↔ x ∈ D.S U p) (hδ : ∀ x, f (D.δ x) = D'.δ (f x))
    (U : Opens X) : D.complex U ≅ D'.complex U :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => (f.ofSubmodules (D.S U p) (D'.S U p) (by
      ext x
      rw [← f.apply_symm_apply x, hS, Submodule.mem_map_equiv, f.apply_symm_apply])).toModuleIso)
    fun p q hpq => by
      obtain rfl : p + 1 = q := hpq
      ext x
      exact Subtype.ext ((D'.complex_d U p _).trans
        ((hδ x.1).symm.trans (congrArg f (D.complex_d U p x).symm)))

/-- Data related by a linear equivalence that respects everything give isomorphic algebras. -/
theorem nonempty_iso_algebra {D D' : SubmoduleData R X} (f : D.E ≃ₗ[R] D'.E)
    (hS : ∀ U p x, f x ∈ D'.S U p ↔ x ∈ D.S U p) (hδ : ∀ x, f (D.δ x) = D'.δ (f x))
    (hm : ∀ x y, f (D.m x y) = D'.m (f x) (f y)) (h1 : f D.one = D'.one) :
    Nonempty (Iso D.algebra D'.algebra) :=
  ⟨.ofMul (complexIso f hS hδ) (fun _ _ _ _ _ _ _ a b => Subtype.ext (hm a.1 b.1))
    (Subtype.ext h1)⟩

theorem inl_mem (a : A) : inl a ∈ koszulSubmodule R A 0 :=
  ⟨fun h => absurd rfl h, fun _ => snd_inl _ _⟩

theorem inr_mem (a : A) : inr a ∈ koszulSubmodule R A (-1) :=
  ⟨fun _ => fst_inr _ _, fun h => absurd rfl h⟩

/-- The Koszul algebras of `c` and `c'` are isomorphic exactly if an isomorphism of the underlying
algebras takes `c` to a unit times `c'`. -/
theorem nonempty_koszul_iso_iff {B : Type u} [CommRing B] [Algebra R B] {c : A} {c' : B} :
    Nonempty (Iso (koszul R X c) (koszul R X c')) ↔
      ∃ (f : A ≃ₐ[R] B) (u : Bˣ), f c = u * c' := by
  constructor
  · rintro ⟨e⟩
    let g : ∀ p, koszulSubmodule R A p ≃ₗ[R] koszulSubmodule R B p := fun p =>
      ((HomologicalComplex.eval _ _ p).mapIso (e.app ⊥)).toLinearEquiv
    have hm : ∀ {p q r : ℤ} (hr : p + q = r) x y z, z.1 = x.1 * y.1 →
        (g r z).1 = (g p x).1 * (g q y).1 := fun {p q r} hr x y z hz =>
      (congrArg (fun z => (g r z).1) (Subtype.ext hz)).trans (congrArg Subtype.val
        (app_mul e (le_refl ⊥) (le_refl ⊥) disjoint_bot_left hr x y))
    let f : A →ₐ[R] B := AlgHom.ofLinearMap
      { toFun := fun a => (g 0 ⟨inl a, inl_mem a⟩).1.fst
        map_add' := fun a b => by
          rw [← fst_add, ← Submodule.coe_add, ← map_add]
          simp
        map_smul' := fun r a => by
          rw [RingHom.id_apply, ← fst_smul, ← Submodule.coe_smul, ← map_smul]
          simp }
      (congrArg (fun z => z.1.fst) (app_one e))
      fun a b => (congrArg fst (hm (zero_add 0) ⟨inl a, inl_mem a⟩ ⟨inl b, inl_mem b⟩
        ⟨_, inl_mem _⟩ (inl_mul _ a b))).trans (fst_mul _ _)
    have hf : ∀ a, (g 0 ⟨inl a, inl_mem a⟩).1 = inl (f a) := fun a =>
      TrivSqZeroExt.ext rfl ((g 0 ⟨inl a, inl_mem a⟩).2.2 (by decide))
    have hb : Function.Bijective f := by
      refine ⟨fun a b hab => ?_, fun b => ?_⟩
      · have := (g 0).injective (Subtype.ext ((hf a).trans ((congrArg inl hab).trans (hf b).symm)))
        exact inl_injective (congrArg Subtype.val this)
      · obtain ⟨x, hx⟩ := (g 0).surjective ⟨inl b, inl_mem b⟩
        have ex : x = ⟨inl x.1.fst, inl_mem _⟩ :=
          Subtype.ext (TrivSqZeroExt.ext rfl (x.2.2 (by decide)))
        exact ⟨x.1.fst, inl_injective ((hf _).symm.trans
          (congrArg Subtype.val ((congrArg (g 0) ex.symm).trans hx)))⟩
    let v := g (-1) ⟨inr 1, inr_mem 1⟩
    obtain ⟨y, hy⟩ := (g (-1)).surjective ⟨inr 1, inr_mem 1⟩
    have hu : f y.1.snd * v.1.snd = 1 := by
      have := congrArg snd ((congrArg Subtype.val hy).symm.trans (hm (zero_add (-1))
        ⟨inl y.1.snd, inl_mem _⟩ ⟨inr 1, inr_mem 1⟩ y
        (TrivSqZeroExt.ext (by simp [y.2.1 (by decide)]) (by simp))))
      rw [hf] at this
      simpa [v] using this.symm
    refine ⟨AlgEquiv.ofBijective f hb, ⟨v.1.snd, f y.1.snd, (mul_comm _ _).trans hu, hu⟩, ?_⟩
    have hd := LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 ((e.app ⊥).hom.comm (-1) (-1 + 1)))
      (⟨inr 1, inr_mem 1⟩ : koszulSubmodule R A (-1))
    have h1 := (koszulData R X c).complex_d ⊥ (-1) ⟨inr 1, inr_mem 1⟩
    have h2 := (koszulData R X c').complex_d ⊥ (-1) v
    have h3 : (g 0 ⟨inl c, inl_mem c⟩).1 = inl (c' * v.1.snd) := by
      refine Eq.trans (congrArg (fun x => (g 0 x).1) (Subtype.ext ?_))
        ((congrArg Subtype.val hd).symm.trans h2)
      exact (h1.trans (congrArg inl (mul_one c))).symm
    exact (inl_injective ((hf c).symm.trans h3)).trans (mul_comm _ _)
  · rintro ⟨f, u, h⟩
    let l : DualNumber A ≃ₗ[R] DualNumber B :=
      { toFun := fun x => inl (f x.fst) + inr (f x.snd * u)
        invFun := fun y => inl (f.symm y.fst) + inr (f.symm (y.snd * u⁻¹.1))
        map_add' := fun x y => by ext <;> simp [add_mul]
        map_smul' := fun r x => by ext <;> simp
        left_inv := fun x => by ext <;> simp [mul_assoc]
        right_inv := fun y => by ext <;> simp [mul_assoc] }
    have hS : ∀ p x, l x ∈ koszulSubmodule R B p ↔ x ∈ koszulSubmodule R A p := fun p x => by
      simp [l, koszulSubmodule]
    have hδ : ∀ x, l (inl (c * x.snd)) = inl (c' * (l x).snd) := fun x => by
      ext <;> simp [l, h]
      ring
    have hm : ∀ x y, l (x * y) = l x * l y := fun x y => by
      ext <;> simp [l]
      ring
    have h1 : l 1 = 1 := by ext <;> simp [l]
    exact nonempty_iso_algebra (D := koszulData R X c) (D' := koszulData R X c') l (fun _ => hS)
      hδ hm h1

/-- Algebras with different differentials are not isomorphic. -/
theorem isEmpty_iso_koszul_one_zero : IsEmpty (Iso (koszul ℝ X (1 : ℝ)) (koszul ℝ X (0 : ℝ))) := by
  rw [← not_nonempty_iff, nonempty_koszul_iso_iff]
  rintro ⟨f, u, h⟩
  simp at h

/-- Isomorphisms of complexes that commute with the extension maps need not make two algebras
isomorphic: the products matter. -/
theorem exists_isEmpty_iso : ∃ F G : PrefactorizationAlgebra.{0} ℝ X,
    (∃ app : ∀ U, F.obj U ≅ G.obj U, ∀ (U V : Opens X) (h : U ≤ V),
      (app U).hom ≫ G.extend h = F.extend h ≫ (app V).hom) ∧
    IsEmpty (Iso F G) := by
  let f : DualNumber (ℝ × ℝ) ≃ₗ[ℝ] DualNumber (DualNumber ℝ) :=
    { toFun := fun x => inl (inl x.fst.1 + inr x.fst.2) + inr (inl x.snd.1 + inr x.snd.2)
      invFun := fun y => inl (y.fst.fst, y.fst.snd) + inr (y.snd.fst, y.snd.snd)
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun r x => by ext <;> simp
      left_inv := fun x => by ext <;> simp
      right_inv := fun y => by ext <;> simp }
  have hS : ∀ p x, f x ∈ koszulSubmodule ℝ (DualNumber ℝ) p ↔ x ∈ koszulSubmodule ℝ (ℝ × ℝ) p :=
    fun p x => by
      simp [f, koszulSubmodule, TrivSqZeroExt.ext_iff, Prod.ext_iff]
  have hδ : ∀ x, f (inl (0 * x.snd)) = inl (0 * (f x).snd) := fun x => by simp
  refine ⟨koszul ℝ X (0 : ℝ × ℝ), koszul ℝ X (0 : DualNumber ℝ),
    ⟨complexIso (D := koszulData ℝ X (0 : ℝ × ℝ)) (D' := koszulData ℝ X (0 : DualNumber ℝ)) f
      (fun _ => hS) hδ, fun U V h => rfl⟩, ?_⟩
  · rw [← not_nonempty_iff, nonempty_koszul_iso_iff]
    rintro ⟨f, -⟩
    have h : f.symm DualNumber.eps * f.symm DualNumber.eps = 0 := by
      rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
    have : f.symm DualNumber.eps = 0 := by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (mul_self_eq_zero.1 h1) (mul_self_eq_zero.1 h2)
    have h3 := congrArg snd ((map_eq_zero_iff f.symm f.symm.injective).1 this)
    simp at h3

/-- The elements of degree zero. -/
def degreeZeroEquiv (R : Type u) [CommRing R] : koszulSubmodule R R 0 ≃ₗ[R] R where
  toFun x := x.1.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨inl a, inl_mem a⟩
  left_inv x := Subtype.ext (TrivSqZeroExt.ext rfl (x.2.2 (by decide)).symm)
  right_inv a := fst_inl R a

/-- The elements of degree `-1`. -/
def degreeNegOneEquiv (R : Type u) [CommRing R] : koszulSubmodule R R (-1) ≃ₗ[R] R where
  toFun x := x.1.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨inr a, inr_mem a⟩
  left_inv x := Subtype.ext (TrivSqZeroExt.ext (x.2.1 (by decide)).symm rfl)
  right_inv a := snd_inr R a

theorem exists_koszul_equiv {S : Type u} [CommRing S] [Algebra R S] (p : ℤ) :
    ∃ f : S ⊗[R] koszulSubmodule R R p ≃ₗ[S] koszulSubmodule S S p, ∀ x,
      (f (1 ⊗ₜ x)).1 = inl (algebraMap R S x.1.fst) + inr (algebraMap R S x.1.snd) := by
  by_cases h0 : p = 0
  · subst h0
    refine ⟨(degreeZeroEquiv R).baseChange R S _ _ ≪≫ₗ AlgebraTensorModule.rid R S S ≪≫ₗ
      (degreeZeroEquiv S).symm, fun x => ?_⟩
    rw [x.2.2 (by decide), map_zero, inr_zero, add_zero, Algebra.algebraMap_eq_smul_one]
    rfl
  by_cases h1 : p = -1
  · subst h1
    refine ⟨(degreeNegOneEquiv R).baseChange R S _ _ ≪≫ₗ AlgebraTensorModule.rid R S S ≪≫ₗ
      (degreeNegOneEquiv S).symm, fun x => ?_⟩
    rw [x.2.1 (by decide), map_zero, inl_zero, zero_add, Algebra.algebraMap_eq_smul_one]
    rfl
  · have h (R : Type u) [CommRing R] : Subsingleton (koszulSubmodule R R p) :=
      ⟨fun x y => Subtype.ext (TrivSqZeroExt.ext ((x.2.1 h0).trans (y.2.1 h0).symm)
        ((x.2.2 h1).trans (y.2.2 h1).symm))⟩
    have := h R
    have := h S
    have : Subsingleton (S ⊗[R] koszulSubmodule R R p) := inferInstance
    refine ⟨0, fun x => ?_⟩
    rw [x.2.1 h0, x.2.2 h1]
    simp

/-- The extension of scalars of the Koszul algebra of `c` is the Koszul algebra of `φ c`. -/
theorem nonempty_iso_koszul {S : Type u} [CommRing S] (φ : R →+* S) (c : R) :
    Nonempty (Iso (scalarExtension φ (koszul R X c)) (koszul S X (φ c))) := by
  let := φ.toAlgebra
  choose f hf using exists_koszul_equiv (R := R) (S := S)
  let g : DualNumber R → DualNumber S := fun y => inl (φ y.fst) + inr (φ y.snd)
  have hδ : ∀ y : DualNumber R, g (inl (c * y.snd)) = inl (φ c * (g y).snd) := fun y => by simp [g]
  have hm : ∀ y z, g (y * z) = g y * g z := fun y z => by ext <;> simp [g]
  have h1 : g 1 = 1 := by ext <;> simp [g]
  refine nonempty_iso_of_equiv (φ := φ) (F := koszul R X c) (G := koszul S X (φ c))
    (fun _ p => f p) (fun U p q hpq a => Subtype.ext ?_)
    (fun {U V W} hU hV h {p q r} hr a b => Subtype.ext ?_) (Subtype.ext ((hf 0 _).trans h1))
  · subst hpq
    refine (hf (p + 1) _).trans ((congrArg g ((koszulData R X c).complex_d U p a)).trans
      ((hδ a.1).trans ?_))
    exact (congrArg (fun y : DualNumber S => inl (φ c * y.snd)) (hf p a).symm).trans
      ((koszulData S X (φ c)).complex_d U p (f p (1 ⊗ₜ a))).symm
  · exact (hf r _).trans ((hm a.1 b.1).trans (congrArg₂ (· * ·) (hf p a).symm (hf q b).symm))

/-- Modulo `ħ` the Koszul algebra of `ħ` has zero differential. -/
theorem nonempty_iso_reduction :
    Nonempty (Iso (scalarExtension PowerSeries.constantCoeff
      (koszul (PowerSeries ℝ) X (PowerSeries.X : PowerSeries ℝ))) (koszul ℝ X (0 : ℝ))) := by
  simpa using nonempty_iso_koszul (X := X) (PowerSeries.constantCoeff (R := ℝ)) PowerSeries.X

end Koszul

end

end FurtherNotions.PrefactorizationAlgebra.Sanity

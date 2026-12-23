import Canon.DerivedGeometry.DG.MultilinearMap
import Canon.DerivedGeometry.QuasiCoherentComplexes
import Canon.Lemmas.DerivedGeometry.DGModule.DegreeZero
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-!
# Global sections of multilinear maps of complexes of sheaves

The global sections of a complex of modules on a scheme over `k` form a dg module over the
algebra of functions, placed in degree zero, the cochain degree `-n` being the degree `n`.  A
multilinear map of complexes over a morphism of schemes gives a multilinear map of these dg
modules over the map of algebras, with the same Koszul signs.

## Main definitions

* `AlgebraicGeometry.Scheme.functionsAlgebra X`, `functionsMap f`: functions as algebras over `k`;
* `AlgebraicGeometry.Scheme.sectionsModule X K`: the dg module of global sections;
* `AlgebraicGeometry.Scheme.sectionsMultilinear`: the multilinear map of global sections.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Koszul DirectSum

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [CommRing k]

/-- The functions of a scheme over `k` are an algebra over `k`. -/
@[implicit_reducible]
def functionsAlgebraStructure (X : Over (Spec (CommRingCat.of k))) : Algebra k Γ(X.left, ⊤) :=
  RingHom.toAlgebra ((ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appTop).hom

attribute [local instance] functionsAlgebraStructure

/-- The functions of a scheme over `k`, as an algebra over `k`. -/
abbrev functionsAlgebra (X : Over (Spec (CommRingCat.of k))) : CommAlgCat.{u} k :=
  CommAlgCat.of k Γ(X.left, ⊤)

/-- Pullback of functions along a morphism over `k`. -/
def functionsMap {X Y : Over (Spec (CommRingCat.of k))} (f : Y ⟶ X) :
    functionsAlgebra X →ₐ[k] functionsAlgebra Y :=
  { f.left.appTop.hom with
    commutes' := fun r => by
      change f.left.appTop.hom (X.hom.appTop.hom _) = Y.hom.appTop.hom _
      rw [← Over.w f, Scheme.Hom.comp_appTop]
      rfl }

/-- The dg module of global sections of a complex of modules. -/
abbrev sectionsModule (X : Over (Spec (CommRingCat.of k)))
    (K : CochainComplex X.left.Modules ℤ) :
    DGModule (CommDGAlgCat.ofAlgebra k (functionsAlgebra X)).obj :=
  DGModule.ofComplex k (A := functionsAlgebra X) (sectionsComplex K ⊤)

variable {X Y : Over (Spec (CommRingCat.of k))} {K : CochainComplex X.left.Modules ℤ}

/-- The section of a homogeneous element of degree `n`, in cochain degree `-n`. -/
def homogSection (u : (sectionsModule X K).Homog) : GradedSection K ⊤ :=
  ⟨-u.degree, (show ⨁ n : ℤ, (sectionsComplex K ⊤).X (-n) from u.val) u.degree⟩

theorem homogSection_eq (u : (sectionsModule X K).Homog) {n : ℤ}
    (y : (sectionsComplex K ⊤).X (-n)) (hd : u.degree = n)
    (hv : u.val = DirectSum.of (fun n : ℤ => (sectionsComplex K ⊤).X (-n)) n y) :
    homogSection u = ⟨-n, y⟩ := by
  subst hd
  unfold homogSection
  rw [hv]
  exact congrArg (Sigma.mk _) (DirectSum.of_eq_same _ _)

theorem exists_val_eq (u : (sectionsModule X K).Homog) :
    ∃ y : (sectionsComplex K ⊤).X (-u.degree),
      u.val = DirectSum.of (fun n : ℤ => (sectionsComplex K ⊤).X (-n)) u.degree y := by
  obtain ⟨y, hy⟩ := u.mem
  exact ⟨y, hy.symm⟩

theorem homogSection_boundary (u : (sectionsModule X K).Homog) :
    homogSection u.boundary = (homogSection u).differential := by
  obtain ⟨y, hy⟩ := exists_val_eq u
  have hb : u.boundary.val = DirectSum.of (fun n : ℤ => (sectionsComplex K ⊤).X (-n)) (u.degree - 1)
      (((sectionsComplex K ⊤).d (-u.degree) (-(u.degree - 1))).hom y) := by
    refine (congrArg (sectionsModule X K).d hy).trans ?_
    exact DGModule.sumDifferential_of (A := functionsAlgebra X) (sectionsComplex K ⊤) _ y
  rw [homogSection_eq (n := u.degree - 1) u.boundary _ rfl hb, homogSection_eq u y rfl hy]
  have key : ∀ m, m = -u.degree + 1 →
      (⟨m, ((sectionsComplex K ⊤).d (-u.degree) m).hom y⟩ : GradedSection K ⊤) =
        ⟨-u.degree + 1, ((sectionsComplex K ⊤).d (-u.degree) (-u.degree + 1)).hom y⟩ := by
    rintro m rfl
    rfl
  exact key _ (by ring)

section Multilinear

variable {p : ℕ} {K' : Fin p → CochainComplex X.left.Modules ℤ}
  {L : CochainComplex Y.left.Modules ℤ} (S : Finset (Fin p)) {c : Fin p → Prop}
  [DecidablePred c] (f : Y ⟶ X)
  (φ : ComplexMultilinearMap f.left (fun a : {a : Fin p // c a} => K' a.1) L)

/-- The sections of the members of a tuple that the map uses. -/
def tupleSections (x : ∀ a, (sectionsModule X (K' a)).Homog) (a : {a : Fin p // c a}) :
    GradedSection (K' a.1) ⊤ :=
  homogSection (x a.1)

/-- The value on a tuple, read in degree `D`. -/
def sectionsValue (x : ∀ a, (sectionsModule X (K' a)).Homog) (D : ℤ) :
    (sectionsModule Y L).carrier :=
  DirectSum.of (fun n : ℤ => (sectionsComplex L ⊤).X (-n)) D
    (φ.app ⊤ (tupleSections x) (-D))

variable {S} (hc : ∀ a, a ∈ S ↔ c a)

omit [DecidablePred c] in
theorem tupleSections_slot (x : ∀ a, (sectionsModule X (K' a)).Homog) {a : Fin p} (ha : c a)
    (z : (sectionsModule X (K' a)).Homog) :
    tupleSections (c := c) (DGModule.slot x a z) =
      Function.update (tupleSections (c := c) x) ⟨a, ha⟩ (homogSection z) := by
  funext b
  by_cases h : b = ⟨a, ha⟩
  · subst h
    simp [tupleSections]
  · rw [Function.update_of_ne h, tupleSections, tupleSections, DGModule.slot,
      Function.update_of_ne fun e => h (Subtype.ext e)]

include hc in
theorem sum_degree_tupleSections (x : ∀ a, (sectionsModule X (K' a)).Homog) :
    ∑ a : {a : Fin p // c a}, (tupleSections x a).1 = -∑ a ∈ S, (x a).degree := by
  rw [Finset.sum_subtype S hc, ← Finset.sum_neg_distrib]
  rfl

include hc in
theorem before_tupleSections (x : ∀ a, (sectionsModule X (K' a)).Homog) (a : {a : Fin p // c a}) :
    (∑ b ∈ Finset.univ.filter (· < a), (tupleSections x b).1).negOnePow =
      (before S a.1 fun b => (x b).degree).negOnePow := by
  rw [before, Finset.sum_subtype S hc, Finset.sum_filter, ← Int.negOnePow_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg Int.negOnePow (Finset.sum_congr rfl fun b _ => ?_)
  by_cases h : b < a
  · rw [if_pos h, if_pos (show b.1 < a.1 from h)]
    exact neg_neg _
  · rw [if_neg h, if_neg (show ¬ b.1 < a.1 from h), neg_zero]

/-- Global sections of a multilinear map of complexes, on the positions of `S`. -/
def sectionsMultilinear :
    MultilinearMap (DGModule.degreeZeroHom (functionsMap f)) (fun a => sectionsModule X (K' a)) S
      (sectionsModule Y L) where
  toFun x := sectionsValue f φ x (∑ a ∈ S, (x a).degree)
  mem' x := ⟨_, rfl⟩
  congr' {x y} h := by
    rw [Finset.sum_congr rfl fun a ha => congrArg DGModule.Homog.degree (h a ha)]
    refine congrArg (DirectSum.of _ _) (congrArg (φ.app ⊤ · _) (funext fun a => ?_))
    exact congrArg homogSection (h a.1 ((hc a.1).2 a.2))
  map_add' {a} ha x n u v hu hv := by
    have hs : ∀ z : (sectionsModule X (K' a)).Homog, z.degree = n →
        ∑ b ∈ S, (DGModule.slot x a z b).degree = n + ∑ b ∈ S.erase a, (x b).degree := by
      intro z hz
      rw [← Finset.add_sum_erase _ _ ha, DGModule.slot, Function.update_self, hz]
      exact congrArg (n + ·) (Finset.sum_congr rfl fun b hb => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)])
    rw [hs _ rfl, hs _ rfl, hs _ rfl]
    simp only [sectionsValue, tupleSections_slot x ((hc a).1 ha)]
    refine (congrArg (DirectSum.of _ _) ?_).trans (map_add _ _ _)
    exact φ.map_add ⊤ (tupleSections x) ⟨a, (hc a).1 ha⟩ (-n)
      ((show ⨁ n : ℤ, (sectionsComplex (K' a) ⊤).X (-n) from u) n)
      ((show ⨁ n : ℤ, (sectionsComplex (K' a) ⊤).X (-n) from v) n) _
  map_smul' {a} ha x e r hr := by
    have hs : ∑ b ∈ S, (DGModule.slot x a ((x a).smul r hr) b).degree =
        e + ∑ b ∈ S, (x b).degree := by
      rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha, DGModule.slot,
        Function.update_self, DGModule.Homog.smul_degree, add_assoc]
      exact congrArg (fun t => e + ((x a).degree + t)) (Finset.sum_congr rfl fun b hb => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)])
    rw [hs, sectionsValue, tupleSections_slot x ((hc a).1 ha)]
    by_cases he : e = 0
    · subst he
      obtain ⟨y, hy⟩ := exists_val_eq (x a)
      have hv : ((x a).smul r hr).val = DirectSum.of
          (fun n : ℤ => (sectionsComplex (K' a) ⊤).X (-n)) (x a).degree
            ((show functionsAlgebra X from r) • y) := by
        rw [DGModule.Homog.smul_val, hy, ← DirectSum.lof_eq_of (functionsAlgebra X),
          ← DirectSum.lof_eq_of (functionsAlgebra X), map_smul]
        rfl
      rw [homogSection_eq _ _ (zero_add _) hv, zero_mul, Int.negOnePow_zero, Units.val_one,
        one_smul, zero_add]
      have h' := φ.map_smul ⊤ (tupleSections x) ⟨a, (hc a).1 ha⟩ (-(x a).degree)
        (show functionsAlgebra X from r) y (-∑ b ∈ S, (x b).degree)
      have hu : Function.update (tupleSections (c := c) x) ⟨a, (hc a).1 ha⟩
          (⟨-(x a).degree, y⟩ : GradedSection (K' a) ⊤) = tupleSections x := by
        rw [Function.update_eq_self_iff, tupleSections, homogSection_eq _ y rfl hy]
      refine (congrArg (DirectSum.of (fun n : ℤ => (sectionsComplex L ⊤).X (-n)) _) (h'.trans
        (congrArg (fun T => f.left.app ⊤ (show functionsAlgebra X from r) •
          φ.app ⊤ T (-∑ b ∈ S, (x b).degree)) hu))).trans ?_
      exact (DirectSum.lof (functionsAlgebra Y) ℤ (fun n : ℤ => (sectionsComplex L ⊤).X (-n))
        _).map_smul _ _
    · obtain rfl : r = 0 := CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg he hr
      have h0 : ∀ {B : DGAlgCat.{u} k} (N : DGModule B) (m : N.carrier),
          (0 : B.carrier) • m = 0 := fun N m => zero_smul _ m
      have hv : ((x a).smul (0 : functionsAlgebra X) hr).val = DirectSum.of
          (fun n : ℤ => (sectionsComplex (K' a) ⊤).X (-n)) (e + (x a).degree) 0 := by
        rw [map_zero, DGModule.Homog.smul_val]
        exact h0 (sectionsModule X (K' a)) _
      rw [homogSection_eq _ _ rfl hv, map_zero]
      refine Eq.trans ?_ ((congrArg (_ • ·) (h0 (sectionsModule Y L) _)).trans (smul_zero _)).symm
      exact (congrArg (DirectSum.of (fun n : ℤ => (sectionsComplex L ⊤).X (-n)) _)
        (map_zero (φ.applyAt ⊤ (tupleSections x) ⟨a, (hc a).1 ha⟩ _ _))).trans (map_zero _)
  d_apply' x := by
    show DGModule.sumDifferential (A := functionsAlgebra Y) _ (sectionsValue f φ x _) = _
    refine (DGModule.sumDifferential_of (A := functionsAlgebra Y) _ _ _).trans ?_
    refine Eq.trans ?_ (Finset.sum_subtype (F := Subtype.fintype c) S hc _).symm
    have key : ∀ m, -(∑ a ∈ S, (x a).degree) + 1 = m →
        ((sectionsComplex L ⊤).d (-∑ a ∈ S, (x a).degree) m).hom
          (φ.app ⊤ (tupleSections x) (-∑ a ∈ S, (x a).degree)) =
          ∑ a : {a : Fin p // c a},
            (∑ b ∈ Finset.univ.filter (· < a), (tupleSections x b).1).negOnePow •
              φ.app ⊤ (Function.update (tupleSections x) a (tupleSections x a).differential) m := by
      rintro m rfl
      exact φ.leibniz ⊤ (tupleSections x) _
    rw [key _ (by ring)]
    refine (map_sum (DirectSum.of (fun n : ℤ => (sectionsComplex L ⊤).X (-n)) _) _ _).trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Units.smul_def, before_tupleSections hc x a]
    refine (map_zsmul (DirectSum.of (fun n : ℤ => (sectionsComplex L ⊤).X (-n)) _) _ _).trans ?_
    refine congrArg _ ?_
    have hD : ∑ b ∈ S, (DGModule.slot x a.1 (x a.1).boundary b).degree =
        (∑ b ∈ S, (x b).degree) - 1 := by
      rw [← Finset.add_sum_erase _ _ ((hc a.1).2 a.2), ← Finset.add_sum_erase _ _ ((hc a.1).2 a.2)]
      rw [DGModule.slot, Function.update_self, DGModule.Homog.boundary_degree,
        Finset.sum_congr rfl fun b hb => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]]
      ring
    rw [sectionsValue, hD, tupleSections_slot x a.2, homogSection_boundary]
    rfl

end Multilinear

end AlgebraicGeometry.Scheme

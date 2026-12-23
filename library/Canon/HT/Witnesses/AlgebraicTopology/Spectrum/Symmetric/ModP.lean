import Canon.AlgebraicTopology.Spectrum.Symmetric.ModP
import Canon.AlgebraicTopology.Spectrum.Symmetric.ModP.Sanity
import Mathlib.CategoryTheory.GradedObject.Monoidal
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection


open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.Pretriangulated

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.ModP

abbrev Vect3 : Type 1 :=
  ModuleCat.{0} (ZMod 3)

abbrev K1Mod : Type 1 :=
  GradedObjectWithShift (1 : ZMod 4) Vect3

instance : Preadditive K1Mod where
  homGroup A B := inferInstanceAs (AddCommGroup (∀ t, A t ⟶ B t))
  add_comp _ _ _ u v w := by
    refine GradedObject.hom_ext _ _ fun t => ?_
    exact Preadditive.add_comp _ _ _ (u t) (v t) (w t)
  comp_add _ _ _ u v w := by
    refine GradedObject.hom_ext _ _ fun t => ?_
    exact Preadditive.comp_add _ _ _ (u t) (v t) (w t)

instance : HasZeroObject K1Mod :=
  inferInstanceAs (HasZeroObject (GradedObject (ZMod 4) Vect3))

instance (k : ℤ) : Functor.Additive (shiftFunctor K1Mod k) :=
  ⟨fun {_ _ _ _} => by
    refine GradedObject.hom_ext _ _ fun t => ?_
    rw [GradedObject.shiftFunctor_map_apply]
    rfl⟩

instance : MonoidalCategory K1Mod := GradedObject.monoidalCategory (C := Vect3) (I := ZMod 4)


def Ex {U V W : Vect3} (p : U ⟶ V) (q : V ⟶ W) : Prop :=
  Function.Exact p.hom q.hom

theorem ex_of_iso {U V W U' V' W' : Vect3}
    {p : U ⟶ V} {q : V ⟶ W} {p' : U' ⟶ V'} {q' : V' ⟶ W'}
    (a : U ⟶ U') (b : V ⟶ V') (c : W ⟶ W')
    [IsIso a] [IsIso b] [IsIso c]
    (sqp : p ≫ b = a ≫ p') (sqq : q ≫ c = b ≫ q') (ex' : Ex p' q') :
    Ex p q := by
  -- the hypotheses, read off on elements
  have onU (u : U) : b.hom (p.hom u) = p'.hom (a.hom u) :=
    congrArg (fun k => k.hom u) sqp
  have onV (v : V) : c.hom (q.hom v) = q'.hom (b.hom v) :=
    congrArg (fun k => k.hom v) sqq
  have secA (u' : U') : a.hom ((inv a).hom u') = u' :=
    congrArg (fun k => k.hom u') (IsIso.inv_hom_id a)
  have backB (v : V) : (inv b).hom (b.hom v) = v :=
    congrArg (fun k => k.hom v) (IsIso.hom_inv_id b)
  have backC (w : W) : (inv c).hom (c.hom w) = w :=
    congrArg (fun k => k.hom w) (IsIso.hom_inv_id c)
  intro v
  constructor
  · intro hv
    obtain ⟨u', hu'⟩ := (ex' (b.hom v)).1 (by rw [← onV, hv, map_zero])
    have agree : b.hom (p.hom ((inv a).hom u')) = b.hom v := by
      rw [onU, secA, hu']
    refine ⟨(inv a).hom u', ?_⟩
    calc p.hom ((inv a).hom u')
        = (inv b).hom (b.hom (p.hom ((inv a).hom u'))) := (backB _).symm
      _ = (inv b).hom (b.hom v) := by rw [agree]
      _ = v := backB v
  · rintro ⟨u, rfl⟩
    have dead : q'.hom (p'.hom (a.hom u)) = 0 := (ex' _).2 ⟨a.hom u, rfl⟩
    calc q.hom (p.hom u)
        = (inv c).hom (c.hom (q.hom (p.hom u))) := (backC _).symm
      _ = (inv c).hom 0 := by rw [onV, onU, dead]
      _ = 0 := map_zero _

theorem ex_neg_left {U V W : Vect3} {p : U ⟶ V} {q : V ⟶ W} :
    Ex (-p) q ↔ Ex p q := by
  -- negating a map does not change its image
  have image (v : V) : v ∈ Set.range (-p).hom ↔ v ∈ Set.range p.hom := by
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨-u, (map_neg p.hom u).trans rfl⟩
    · rintro ⟨u, rfl⟩
      refine ⟨-u, ?_⟩
      show -(p.hom (-u)) = p.hom u
      rw [map_neg, neg_neg]
  exact ⟨fun ex v => (ex v).trans (image v), fun ex v => (ex v).trans (image v).symm⟩

theorem ex_neg_right {U V W : Vect3} {p : U ⟶ V} {q : V ⟶ W} :
    Ex p (-q) ↔ Ex p q := by
  -- negating a map does not change its kernel
  have kernel (v : V) : (-q).hom v = 0 ↔ q.hom v = 0 := by
    change -(q.hom v) = 0 ↔ q.hom v = 0
    exact neg_eq_zero
  exact ⟨fun ex v => (kernel v).symm.trans (ex v), fun ex v => (kernel v).trans (ex v)⟩

def IsExactTriangle (S : Triangle K1Mod) : Prop :=
  ∀ t, Ex (S.mor₁ t) (S.mor₂ t) ∧ Ex (S.mor₂ t) (S.mor₃ t) ∧
    Ex (S.mor₃ t) ((S.mor₁⟦(1 : ℤ)⟧') t)

def coneObj {A B : K1Mod} (u : A ⟶ B) : K1Mod := fun t =>
  ModuleCat.of (ZMod 3)
    ((B t ⧸ LinearMap.range (u t).hom) × LinearMap.ker ((u⟦(1 : ℤ)⟧') t).hom)

def coneMor₂ {A B : K1Mod} (u : A ⟶ B) : B ⟶ coneObj u := fun t =>
  ModuleCat.ofHom (LinearMap.prod (LinearMap.range (u t).hom).mkQ 0)

def coneMor₃ {A B : K1Mod} (u : A ⟶ B) : coneObj u ⟶ A⟦(1 : ℤ)⟧ := fun t =>
  ModuleCat.ofHom ((LinearMap.ker ((u⟦(1 : ℤ)⟧') t).hom).subtype ∘ₗ LinearMap.snd _ _ _)

theorem cone_isExact {A B : K1Mod} (u : A ⟶ B) :
    IsExactTriangle (Triangle.mk u (coneMor₂ u) (coneMor₃ u)) := by
  have exB (t : ZMod 4) : Ex (u t) (coneMor₂ u t) := by
    intro b
    change ((Submodule.Quotient.mk b : B t ⧸ LinearMap.range (u t).hom),
      (0 : LinearMap.ker ((u⟦(1 : ℤ)⟧') t).hom)) = 0 ↔ b ∈ Set.range (u t).hom
    rw [Prod.mk_eq_zero]
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨⟨a, ha⟩, -⟩
      exact ⟨a, ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  have exC (t : ZMod 4) : Ex (coneMor₂ u t) (coneMor₃ u t) := by
    intro c
    change ((c.2 : (A⟦(1 : ℤ)⟧) t) = 0 ↔ _)
    refine ⟨fun hc => ?_, ?_⟩
    · obtain ⟨b, hb⟩ := Submodule.mkQ_surjective _ c.1
      exact ⟨b, Prod.ext hb (Subtype.ext hc.symm)⟩
    · rintro ⟨b, rfl⟩
      rfl
  have exA (t : ZMod 4) : Ex (coneMor₃ u t) ((u⟦(1 : ℤ)⟧') t) := by
    intro a
    constructor
    · intro ha
      exact ⟨(0, ⟨a, ha⟩), rfl⟩
    · rintro ⟨c, rfl⟩
      exact c.2.2
  intro t
  exact ⟨exB t, exC t, exA t⟩

theorem fill {A B C A₁ B₁ A' B' C' A₁' B₁' : Vect3}
    {p : A ⟶ B} {q : B ⟶ C} {r : C ⟶ A₁} {p₁ : A₁ ⟶ B₁}
    {p' : A' ⟶ B'} {q' : B' ⟶ C'} {r' : C' ⟶ A₁'} {p₁' : A₁' ⟶ B₁'}
    (u : A ⟶ A') (v : B ⟶ B') (u₁ : A₁ ⟶ A₁') (v₁ : B₁ ⟶ B₁')
    (e₁ : Ex p q) (e₂ : Ex q r) (e₃ : Ex r p₁)
    (e₁' : Ex p' q') (e₂' : Ex q' r') (e₃' : Ex r' p₁')
    (s : p ≫ v = u ≫ p') (s₁ : p₁ ≫ v₁ = u₁ ≫ p₁') :
    ∃ w : C ⟶ C', q ≫ w = v ≫ q' ∧ r ≫ u₁ = w ≫ r' := by
  -- over a field every linear map has a generalized inverse
  have ginv {M N : Vect3} (m : M ⟶ N) :
      ∃ n : N →ₗ[ZMod 3] M, ∀ x : M, m.hom (n (m.hom x)) = m.hom x := by
    obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range m.hom)
    obtain ⟨j, hj⟩ := LinearMap.exists_rightInverse_of_surjective m.hom.rangeRestrict
      (LinearMap.range_rangeRestrict _)
    let d : LinearMap.range m.hom →ₗ[ZMod 3] M := j
    let z : K →ₗ[ZMod 3] M := 0
    let n := LinearMap.ofIsCompl hK d z
    have hd (x : M) : m.hom (d ⟨m.hom x, ⟨x, rfl⟩⟩) = m.hom x :=
      congrArg Subtype.val (LinearMap.congr_fun hj ⟨m.hom x, ⟨x, rfl⟩⟩)
    have onImage (x : M) : n (m.hom x) = d ⟨m.hom x, ⟨x, rfl⟩⟩ :=
      LinearMap.ofIsCompl_apply_left hK ⟨m.hom x, ⟨x, rfl⟩⟩
    exact ⟨n, fun x => (congrArg (fun y : M => m.hom y) (onImage x)).trans (hd x)⟩
  obtain ⟨m, hm⟩ := ginv q
  obtain ⟨n, hn⟩ := ginv r'
  -- `q' ∘ v` vanishes wherever `q` does
  have kill (b : B) (hb : q.hom b = 0) : q'.hom (v.hom b) = 0 := by
    obtain ⟨a, rfl⟩ := (e₁ b).1 hb
    have sq : v.hom (p.hom a) = p'.hom (u.hom a) := congrArg (fun k => k.hom a) s
    rw [sq]
    exact (e₁' _).2 ⟨u.hom a, rfl⟩
  -- `n` lifts `u₁ ∘ r` through `r'`
  have lifts (c : C) : r'.hom (n (u₁.hom (r.hom c))) = u₁.hom (r.hom c) := by
    have sq : v₁.hom (p₁.hom (r.hom c)) = p₁'.hom (u₁.hom (r.hom c)) :=
      congrArg (fun k => k.hom (r.hom c)) s₁
    have dead : p₁.hom (r.hom c) = 0 := (e₃ _).2 ⟨c, rfl⟩
    obtain ⟨c', hc'⟩ := (e₃' (u₁.hom (r.hom c))).1 (by rw [← sq, dead, map_zero])
    rw [← hc']
    exact hn c'
  -- the filler is the sum of the lift and a correction coming from `B`
  let w : C →ₗ[ZMod 3] C' := n ∘ₗ u₁.hom ∘ₗ r.hom + q'.hom ∘ₗ v.hom ∘ₗ m
  have hw (c : C) : w c = n (u₁.hom (r.hom c)) + q'.hom (v.hom (m c)) := rfl
  have overB (b : B) : w (q.hom b) = q'.hom (v.hom b) := by
    have dead : r.hom (q.hom b) = 0 := (e₂ _).2 ⟨b, rfl⟩
    have agree := kill (m (q.hom b) - b) (by rw [map_sub, hm, sub_self])
    rw [map_sub v.hom, map_sub q'.hom] at agree
    rw [hw, dead, map_zero, map_zero, zero_add]
    exact sub_eq_zero.1 agree
  have overC (c : C) : u₁.hom (r.hom c) = r'.hom (w c) := by
    have dead : r'.hom (q'.hom (v.hom (m c))) = 0 := (e₂' _).2 ⟨_, rfl⟩
    rw [hw, map_add, lifts, dead, add_zero]
  exact ⟨ModuleCat.ofHom w, ModuleCat.hom_ext (LinearMap.ext fun b => overB b),
    ModuleCat.hom_ext (LinearMap.ext fun c => overC c)⟩

theorem eq_zero_of_isZero {X : K1Mod} (hX : IsZero X) (i : ZMod 4) (x : X i) : x = 0 := by
  have collapse : 𝟙 X = (0 : X ⟶ X) := hX.eq_of_src _ _
  exact congrArg (fun k => (k i).hom x) collapse

theorem isExact_of_iso {S T : Triangle K1Mod} (j : T ≅ S) (hS : IsExactTriangle S) :
    IsExactTriangle T := by
  have next : T.mor₁⟦(1 : ℤ)⟧' ≫ j.hom.hom₂⟦(1 : ℤ)⟧' =
      j.hom.hom₁⟦(1 : ℤ)⟧' ≫ S.mor₁⟦(1 : ℤ)⟧' := by
    rw [← Functor.map_comp, ← Functor.map_comp, j.hom.comm₁]
  intro i
  -- in degree `i` all the vertical maps are invertible
  have inv₁ : IsIso (j.hom.hom₁ i) := inferInstanceAs (IsIso ((Triangle.π₁.mapIso j).hom i))
  have inv₂ : IsIso (j.hom.hom₂ i) := inferInstanceAs (IsIso ((Triangle.π₂.mapIso j).hom i))
  have inv₃ : IsIso (j.hom.hom₃ i) := inferInstanceAs (IsIso ((Triangle.π₃.mapIso j).hom i))
  have inv₄ : IsIso ((j.hom.hom₁⟦(1 : ℤ)⟧') i) := inferInstanceAs
    (IsIso (((shiftFunctor K1Mod (1 : ℤ)).mapIso (Triangle.π₁.mapIso j)).hom i))
  have inv₅ : IsIso ((j.hom.hom₂⟦(1 : ℤ)⟧') i) := inferInstanceAs
    (IsIso (((shiftFunctor K1Mod (1 : ℤ)).mapIso (Triangle.π₂.mapIso j)).hom i))
  refine ⟨?_, ?_, ?_⟩
  · exact ex_of_iso (j.hom.hom₁ i) (j.hom.hom₂ i) (j.hom.hom₃ i)
      (congrArg (fun k => k i) j.hom.comm₁) (congrArg (fun k => k i) j.hom.comm₂) (hS i).1
  · exact ex_of_iso (j.hom.hom₂ i) (j.hom.hom₃ i) ((j.hom.hom₁⟦(1 : ℤ)⟧') i)
      (congrArg (fun k => k i) j.hom.comm₂) (congrArg (fun k => k i) j.hom.comm₃) (hS i).2.1
  · exact ex_of_iso (j.hom.hom₃ i) ((j.hom.hom₁⟦(1 : ℤ)⟧') i) ((j.hom.hom₂⟦(1 : ℤ)⟧') i)
      (congrArg (fun k => k i) j.hom.comm₃) (congrArg (fun k => k i) next) (hS i).2.2

theorem contractible_isExact (A : K1Mod) : IsExactTriangle (contractibleTriangle A) := by
  intro i
  have nil := eq_zero_of_isZero (isZero_zero K1Mod) i
  have fixed (a : (A⟦(1 : ℤ)⟧) i) :
      (((shiftFunctor K1Mod (1 : ℤ)).map (𝟙 A)) i).hom a = a := by
    rw [CategoryTheory.Functor.map_id]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · exact fun a => ⟨fun _ => ⟨a, rfl⟩, fun _ => nil _⟩
  · exact fun o => ⟨fun _ => ⟨0, (nil _).trans (nil _).symm⟩, fun _ => rfl⟩
  · intro a
    constructor
    · intro ha
      refine ⟨0, ?_⟩
      rw [map_zero]
      exact ((fixed a).symm.trans ha).symm
    · rintro ⟨o, ho⟩
      have ha : a = 0 := by
        rw [← ho, nil o]
        exact map_zero _
      exact (fixed a).trans ha

theorem isExact_rotate_iff (S : Triangle K1Mod) : IsExactTriangle S ↔
    IsExactTriangle S.rotate := by
  refine ⟨fun hS i => ⟨(hS i).2.1, ?_, ?_⟩, fun hR i => ⟨?_, (hR i).1, ?_⟩⟩
  · change Ex (S.mor₃ i) (-((S.mor₁⟦(1 : ℤ)⟧') i))
    exact ex_neg_right.2 (hS i).2.2
  · change Ex (-((S.mor₁⟦(1 : ℤ)⟧') i)) ((S.mor₂⟦(1 : ℤ)⟧') i)
    exact ex_neg_left.2 (hS (i + (1 : ℤ) • (1 : ZMod 4))).1
  · -- every degree is the successor of another one, where the rotated triangle is exact
    obtain ⟨j, rfl⟩ : ∃ j : ZMod 4, j + (1 : ℤ) • (1 : ZMod 4) = i :=
      ⟨i - (1 : ℤ) • (1 : ZMod 4), sub_add_cancel _ _⟩
    have below : Ex (-((S.mor₁⟦(1 : ℤ)⟧') j)) ((S.mor₂⟦(1 : ℤ)⟧') j) := (hR j).2.2
    exact ex_neg_left.1 below
  · have signed : Ex (S.mor₃ i) (-((S.mor₁⟦(1 : ℤ)⟧') i)) := (hR i).2.1
    exact ex_neg_right.1 signed

instance : CategoryTheory.Pretriangulated K1Mod where
  distinguishedTriangles := {S | IsExactTriangle S}
  isomorphic_distinguished _ hS _ j := isExact_of_iso j hS
  contractible_distinguished A := contractible_isExact A
  distinguished_cocone_triangle u := ⟨coneObj u, coneMor₂ u, coneMor₃ u, cone_isExact u⟩
  rotate_distinguished_triangle S := isExact_rotate_iff S
  complete_distinguished_triangle_morphism S T hS hT u v sq := by
    have exS : IsExactTriangle S := hS
    have exT : IsExactTriangle T := hT
    have next : S.mor₁⟦(1 : ℤ)⟧' ≫ v⟦(1 : ℤ)⟧' = u⟦(1 : ℤ)⟧' ≫ T.mor₁⟦(1 : ℤ)⟧' := by
      rw [← Functor.map_comp, ← Functor.map_comp, sq]
    -- each degree has its own filler
    have fillers (i : ZMod 4) : ∃ w : S.obj₃ i ⟶ T.obj₃ i,
        S.mor₂ i ≫ w = v i ≫ T.mor₂ i ∧ S.mor₃ i ≫ (u⟦(1 : ℤ)⟧') i = w ≫ T.mor₃ i :=
      fill (u i) (v i) ((u⟦(1 : ℤ)⟧') i) ((v⟦(1 : ℤ)⟧') i)
        (exS i).1 (exS i).2.1 (exS i).2.2 (exT i).1 (exT i).2.1 (exT i).2.2
        (congrArg (fun k => k i) sq) (congrArg (fun k => k i) next)
    choose w hw using fillers
    refine ⟨w, ?_, ?_⟩
    · exact GradedObject.hom_ext _ _ fun i => (hw i).1
    · exact GradedObject.hom_ext _ _ fun i => (hw i).2

theorem isZero_of_isIso_eq_zero {X Y : K1Mod} (u : X ⟶ Y) (hu : IsIso u) (hz : u = 0) :
    IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 X = u ≫ inv u := (IsIso.hom_inv_id u).symm
    _ = (0 : X ⟶ Y) ≫ inv u := congrArg (fun k : X ⟶ Y => k ≫ inv u) hz
    _ = 0 := zero_comp

def unitOne : (𝟙_ K1Mod) 0 :=
  (GradedObject.Monoidal.tensorUnit₀ (C := Vect3) (I := ZMod 4)).inv.hom (1 : ZMod 3)

theorem unitOne_ne_zero : unitOne ≠ 0 := by
  intro vanish
  -- compare with the ground field, where `unitOne` becomes `1`
  have isOne : (GradedObject.Monoidal.tensorUnit₀ (C := Vect3) (I := ZMod 4)).hom.hom unitOne =
      (1 : ZMod 3) :=
    congrArg (fun k => k.hom (1 : ZMod 3))
      (GradedObject.Monoidal.tensorUnit₀ (C := Vect3) (I := ZMod 4)).inv_hom_id
  have isNil :=
    congrArg (GradedObject.Monoidal.tensorUnit₀ (C := Vect3) (I := ZMod 4)).hom.hom vanish
  rw [map_zero] at isNil
  exact (by decide : (1 : ZMod 3) ≠ 0) (isOne.symm.trans isNil)

theorem three_smul_unit_apply (i : ZMod 4) (x : (𝟙_ K1Mod) i) :
    (((((3 : ℕ) : ℤ) ^ 1 • 𝟙 (𝟙_ K1Mod)) i).hom x) = 0 := by
  have vanish : (((((3 : ℕ) : ℤ) ^ 1 : ℤ)) : ZMod 3) = 0 := by decide
  change (((3 : ℕ) : ℤ) ^ 1 • x) = 0
  rw [← Int.cast_smul_eq_zsmul (ZMod 3), vanish, zero_smul]

def moore3 : MooreSpectrum K1Mod 3 1 :=
  { obj :=
      coneObj ((((3 : ℕ) : ℤ) ^ 1) • 𝟙 (𝟙_ K1Mod))
    incl := coneMor₂ _
    bdry := coneMor₃ _
    distinguished := cone_isExact _ }

theorem moore3_not_isZero : ¬ IsZero moore3.obj := by
  intro hM
  -- otherwise `unitOne` would be zero in the cokernel of multiplication by three
  have both := eq_zero_of_isZero hM 0
    ((Submodule.mkQ _ unitOne, 0) :
      (coneObj ((((3 : ℕ) : ℤ) ^ 1) • 𝟙 (𝟙_ K1Mod))) 0)
  have inCoker : Submodule.mkQ _ unitOne = 0 := congrArg Prod.fst both
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at inCoker
  obtain ⟨x, hx⟩ := inCoker
  exact unitOne_ne_zero (hx.symm.trans (three_smul_unit_apply 0 x))


theorem unit_not_isZero : ¬ IsZero (𝟙_ K1Mod) :=
  fun hU => unitOne_ne_zero (eq_zero_of_isZero hU 0 unitOne)

theorem adamsPeriod_three_smul_one : ((MooreSpectrum.adamsPeriod 3 : ℕ) : ℤ) •
    (1 : ZMod 4) = 0 := by
  rw [Sanity.adamsPeriod_three]
  decide

def periodicity (A : K1Mod) :
    A⟦((MooreSpectrum.adamsPeriod 3 : ℕ) : ℤ)⟧ ≅ A :=
  GradedObject.isoMk _ _ fun t => eqToIso (by
    change A (t + ((MooreSpectrum.adamsPeriod 3 : ℕ) : ℤ) • (1 : ZMod 4)) = A t
    rw [adamsPeriod_three_smul_one, add_zero t])

def v1 :
    moore3.obj⟦((MooreSpectrum.adamsPeriod 3 : ℕ) : ℤ)⟧ ⟶ moore3.obj :=
  (periodicity moore3.obj).hom

instance : IsIso v1 :=
  inferInstanceAs (IsIso (periodicity moore3.obj).hom)

def adamsSelfMapK1 :
    AdamsSelfMap K1Mod 3 (𝟙_ K1Mod) where
  moore := moore3
  v := v1
  homology_bijective _ := by
    refine ⟨fun f g hfg => ?_, fun g => ⟨g ≫ inv ((𝟙_ K1Mod) ◁ v1), ?_⟩⟩
    · exact (cancel_mono ((𝟙_ K1Mod) ◁ v1)).1 hfg
    · simp

theorem adamsSelfMapK1_moore_not_isZero :
    ¬ IsZero adamsSelfMapK1.moore.obj := fun hZ => moore3_not_isZero hZ

theorem adamsSelfMapK1_v_ne_zero : adamsSelfMapK1.v ≠ 0 := by
  intro hv
  -- A vanishing isomorphism has zero source, and the source is isomorphic to the Moore object.
  have hsrc := isZero_of_isIso_eq_zero v1 inferInstance hv
  exact moore3_not_isZero (hsrc.of_iso (periodicity moore3.obj).symm)

end Symmetric.ModP
end HT.Witnesses.AlgebraicTopology.Spectrum

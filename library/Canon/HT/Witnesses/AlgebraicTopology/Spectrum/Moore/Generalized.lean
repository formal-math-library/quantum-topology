import Canon.AlgebraicTopology.Spectrum.Moore.Generalized
import Mathlib.CategoryTheory.GradedObject.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection
import Mathlib.Data.Fin.VecNotation


open CategoryTheory
open Limits MonoidalCategory
open CategoryTheory.Pretriangulated

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Moore.Generalized

abbrev R : Type := Fin 3 → ZMod 2

abbrev VectR : Type 1 :=
  ModuleCat.{0} R

abbrev Chrom : Type 1 :=
  GradedObjectWithShift (1 : ZMod 2) VectR

instance : Preadditive Chrom where
  homGroup A B := inferInstanceAs (AddCommGroup (∀ t, A t ⟶ B t))
  add_comp _ _ _ p q r := GradedObject.hom_ext _ _ fun t =>
    Preadditive.add_comp _ _ _ (p t) (q t) (r t)
  comp_add _ _ _ p q r := GradedObject.hom_ext _ _ fun t =>
    Preadditive.comp_add _ _ _ (p t) (q t) (r t)

instance : HasZeroObject Chrom :=
  inferInstanceAs (HasZeroObject (GradedObject (ZMod 2) VectR))

instance (k : ℤ) :
    (shiftFunctor Chrom k).Additive :=
  ⟨fun {_ _ _ _} => GradedObject.hom_ext _ _ fun t => by
    rw [GradedObject.shiftFunctor_map_apply]
    rfl⟩

instance : MonoidalCategory Chrom := GradedObject.monoidalCategory (C := VectR) (I := ZMod 2)


def Ex {L M N : VectR} (u : L ⟶ M) (v : M ⟶ N) : Prop :=
  Function.Exact u.hom v.hom

theorem ex_of_iso {L M N L' M' N' : VectR}
    {u : L ⟶ M} {v : M ⟶ N} {u' : L' ⟶ M'} {v' : M' ⟶ N'}
    (i : L ⟶ L') (j : M ⟶ M') (k : N ⟶ N') [IsIso i] [IsIso j] [IsIso k]
    (hu : u ≫ j = i ≫ u') (hv : v ≫ k = j ≫ v') (hex : Ex u' v') :
    Ex u v := by
  -- Isomorphisms are injective on elements.
  have mono {P Q : VectR} (p : P ⟶ Q) [IsIso p] {a b : P} (hab : p.hom a = p.hom b) :
      a = b := by
    have ret (z : P) : (inv p).hom (p.hom z) = z :=
      congrArg (fun w => w.hom z) (IsIso.hom_inv_id p)
    rw [← ret a, hab, ret]
  have sqL (x : L) : j.hom (u.hom x) = u'.hom (i.hom x) :=
    congrArg (fun w => w.hom x) hu
  have sqN (y : M) : k.hom (v.hom y) = v'.hom (j.hom y) :=
    congrArg (fun w => w.hom y) hv
  have secL (x : L') : i.hom ((inv i).hom x) = x :=
    congrArg (fun w => w.hom x) (IsIso.inv_hom_id i)
  intro y
  constructor
  · intro hy
    have hjy : v'.hom (j.hom y) = 0 := by rw [← sqN, hy, map_zero]
    obtain ⟨x, hx⟩ := (hex (j.hom y)).1 hjy
    refine ⟨(inv i).hom x, mono j ?_⟩
    rw [sqL, secL, hx]
  · rintro ⟨x, rfl⟩
    refine mono k ?_
    rw [sqN, sqL, (hex _).2 ⟨_, rfl⟩, map_zero]

theorem ex_neg_left {L M N : VectR} {u : L ⟶ M} {v : M ⟶ N} :
    Ex (-u) v ↔ Ex u v := by
  have sameRange (m : M) : m ∈ Set.range (-u).hom ↔ m ∈ Set.range u.hom := by
    constructor
    · rintro ⟨l, rfl⟩
      exact ⟨-l, map_neg u.hom l⟩
    · rintro ⟨l, rfl⟩
      refine ⟨-l, ?_⟩
      show -(u.hom (-l)) = u.hom l
      rw [map_neg, neg_neg]
  exact forall_congr' fun m => iff_congr Iff.rfl (sameRange m)

theorem ex_neg_right {L M N : VectR} {u : L ⟶ M} {v : M ⟶ N} :
    Ex u (-v) ↔ Ex u v :=
  forall_congr' fun m => by
    have hm : (-v).hom m = -(v.hom m) := rfl
    rw [hm, neg_eq_zero]

def IsExactTriangle (D : Triangle Chrom) : Prop :=
  ∀ i, Ex (D.mor₁ i) (D.mor₂ i) ∧
    Ex (D.mor₂ i) (D.mor₃ i) ∧ Ex (D.mor₃ i) ((D.mor₁⟦(1 : ℤ)⟧') i)

def coneObj {A B : Chrom} (u : A ⟶ B) : Chrom := fun i =>
  ModuleCat.of R
    ((B i ⧸ LinearMap.range (u i).hom) × LinearMap.ker ((u⟦(1 : ℤ)⟧') i).hom)

def coneMor₂ {A B : Chrom} (u : A ⟶ B) : B ⟶ coneObj u := fun i =>
  ModuleCat.ofHom (LinearMap.prod (LinearMap.range (u i).hom).mkQ 0)

def coneMor₃ {A B : Chrom} (u : A ⟶ B) : coneObj u ⟶ A⟦(1 : ℤ)⟧ := fun i =>
  ModuleCat.ofHom
    ((LinearMap.ker ((u⟦(1 : ℤ)⟧') i).hom).subtype ∘ₗ LinearMap.snd _ _ _)

theorem cone_isExact {A B : Chrom} (u : A ⟶ B) :
    IsExactTriangle (Triangle.mk u (coneMor₂ u) (coneMor₃ u)) := by
  intro i
  have atB : Ex (u i) (coneMor₂ u i) := by
    intro b
    change ((Submodule.Quotient.mk b : B i ⧸ LinearMap.range (u i).hom),
      (0 : LinearMap.ker ((u⟦(1 : ℤ)⟧') i).hom)) = 0 ↔ b ∈ Set.range (u i).hom
    rw [Prod.mk_eq_zero]
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨fun hb => hb.1, fun hb => ⟨hb, rfl⟩⟩
  have atCone : Ex (coneMor₂ u i) (coneMor₃ u i) := by
    intro c
    change ((c.2 : (A⟦(1 : ℤ)⟧) i) = 0 ↔ _)
    refine ⟨fun hc => ?_, ?_⟩
    · rcases Submodule.mkQ_surjective _ c.1 with ⟨b, hb⟩
      exact ⟨b, Prod.ext hb (Subtype.ext hc.symm)⟩
    · rintro ⟨b, rfl⟩
      rfl
  have atShift : Ex (coneMor₃ u i) ((u⟦(1 : ℤ)⟧') i) := by
    intro a
    constructor
    · intro ha
      exact ⟨(0, ⟨a, ha⟩), rfl⟩
    · rintro ⟨c, rfl⟩
      exact c.2.2
  exact ⟨atB, atCone, atShift⟩

theorem fill {A B C D E A' B' C' D' E' : VectR}
    {p : A ⟶ B} {q : B ⟶ C} {r : C ⟶ D} {s : D ⟶ E}
    {p' : A' ⟶ B'} {q' : B' ⟶ C'} {r' : C' ⟶ D'} {s' : D' ⟶ E'}
    (ka : A ⟶ A') (kb : B ⟶ B') (kd : D ⟶ D') (ke : E ⟶ E')
    (exB : Ex p q) (exC : Ex q r) (exD : Ex r s)
    (exB' : Ex p' q') (exC' : Ex q' r') (exD' : Ex r' s')
    (sqAB : p ≫ kb = ka ≫ p') (sqDE : s ≫ ke = kd ≫ s') :
    ∃ kc : C ⟶ C', q ≫ kc = kb ≫ q' ∧ r ≫ kd = kc ≫ r' := by
  -- Over a semisimple ring every map has a linear section over its image.
  have hasSection {P Q : VectR} (g : P ⟶ Q) :
      ∃ l : LinearMap.range g.hom →ₗ[R] P,
        ∀ z : LinearMap.range g.hom, g.hom (l z) = (z : Q) := by
    have : Module.Projective R (LinearMap.range g.hom) :=
      Module.projective_of_isSemisimpleRing R _
    obtain ⟨l, hl⟩ := LinearMap.exists_rightInverse_of_surjective g.hom.rangeRestrict
      (LinearMap.range_rangeRestrict _)
    refine ⟨l, fun z => ?_⟩
    have hz := LinearMap.congr_fun hl z
    exact congrArg Subtype.val hz
  obtain ⟨secq, hsecq⟩ := hasSection q
  obtain ⟨secr, hsecr⟩ := hasSection r'
  have kill (y : B) (hy : q.hom y = 0) : q'.hom (kb.hom y) = 0 := by
    obtain ⟨x, rfl⟩ := (exB y).1 hy
    have sq : kb.hom (p.hom x) = p'.hom (ka.hom x) := congrArg (fun w => w.hom x) sqAB
    rw [sq]
    exact (exB' _).2 ⟨_, rfl⟩
  -- The value on the image of `q` does not depend on the section.
  obtain ⟨onIm, honIm⟩ : ∃ l : LinearMap.range q.hom →ₗ[R] C',
      ∀ y : B, l ⟨q.hom y, ⟨y, rfl⟩⟩ = q'.hom (kb.hom y) := by
    refine ⟨q'.hom ∘ₗ kb.hom ∘ₗ secq, fun y => ?_⟩
    have hback : q.hom (secq ⟨q.hom y, ⟨y, rfl⟩⟩) = q.hom y := hsecq _
    have hdiff : q.hom (secq ⟨q.hom y, ⟨y, rfl⟩⟩ - y) = 0 := by
      rw [map_sub, hback, sub_self]
    have hzero := kill _ hdiff
    rw [map_sub, map_sub] at hzero
    have heq := sub_eq_zero.1 hzero
    exact heq
  have lands (z : C) : kd.hom (r.hom z) ∈ LinearMap.range r'.hom := by
    have sq : ke.hom (s.hom (r.hom z)) = s'.hom (kd.hom (r.hom z)) :=
      congrArg (fun w => w.hom (r.hom z)) sqDE
    refine (exD' _).1 ?_
    rw [← sq, (exD _).2 ⟨_, rfl⟩, map_zero]
  -- Away from the image, lift through `r'`.
  obtain ⟨K, hK⟩ := exists_isCompl (LinearMap.range q.hom)
  obtain ⟨offIm, hoffIm⟩ : ∃ l : K →ₗ[R] C',
      ∀ w : K, r'.hom (l w) = kd.hom (r.hom w) :=
    ⟨secr ∘ₗ (kd.hom ∘ₗ r.hom ∘ₗ K.subtype).codRestrict _ (fun w => lands w),
      fun w => hsecr ⟨kd.hom (r.hom w), lands w⟩⟩
  let kc := LinearMap.ofIsCompl hK onIm offIm
  have onL (y : B) : kc (q.hom y) = q'.hom (kb.hom y) := by
    rw [← honIm y]
    exact LinearMap.ofIsCompl_apply_left hK ⟨q.hom y, ⟨y, rfl⟩⟩
  have onR (w : K) : kc (w : C) = offIm w := LinearMap.ofIsCompl_apply_right hK w
  have sqC (z : C) : kd.hom (r.hom z) = r'.hom (kc z) := by
    have hz : z ∈ LinearMap.range q.hom ⊔ K := by
      rw [hK.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hv
    have partL : kd.hom (r.hom (q.hom y)) = r'.hom (kc (q.hom y)) := by
      rw [onL, (exC' _).2 ⟨_, rfl⟩, (exC _).2 ⟨_, rfl⟩, map_zero]
    have partR : kd.hom (r.hom w) = r'.hom (kc w) := by
      have hk : kc w = offIm ⟨w, hw⟩ := onR ⟨w, hw⟩
      rw [hk]
      exact (hoffIm ⟨w, hw⟩).symm
    simp only [map_add, partL, partR]
  refine ⟨ModuleCat.ofHom kc, ?_, ?_⟩
  · exact ModuleCat.hom_ext (LinearMap.ext fun y => onL y)
  · exact ModuleCat.hom_ext (LinearMap.ext fun z => sqC z)

theorem eq_zero_of_isZero {O : Chrom} (hO : IsZero O) (i : ZMod 2) (x : O i) : x = 0 := by
  have idZero : 𝟙 O = 0 := hO.eq_of_src _ _
  exact congrArg (fun w => (w i).hom x) idZero

theorem isExact_of_iso {D D' : Triangle Chrom} (j : D' ≅ D) (hD : IsExactTriangle D) :
    IsExactTriangle D' := by
  intro i
  have atDeg {A B : Chrom} (k : A ≅ B) : IsIso (k.hom i) :=
    ⟨⟨k.inv i, congrArg (fun w => w i) k.hom_inv_id, congrArg (fun w => w i) k.inv_hom_id⟩⟩
  have : IsIso (j.hom.hom₁ i) := atDeg (Triangle.π₁.mapIso j)
  have : IsIso (j.hom.hom₂ i) := atDeg (Triangle.π₂.mapIso j)
  have : IsIso (j.hom.hom₃ i) := atDeg (Triangle.π₃.mapIso j)
  have : IsIso ((j.hom.hom₁⟦(1 : ℤ)⟧') i) :=
    atDeg ((shiftFunctor Chrom (1 : ℤ)).mapIso (Triangle.π₁.mapIso j))
  have : IsIso ((j.hom.hom₂⟦(1 : ℤ)⟧') i) :=
    atDeg ((shiftFunctor Chrom (1 : ℤ)).mapIso (Triangle.π₂.mapIso j))
  have sqShift : D'.mor₁⟦(1 : ℤ)⟧' ≫ j.hom.hom₂⟦(1 : ℤ)⟧' =
      j.hom.hom₁⟦(1 : ℤ)⟧' ≫ D.mor₁⟦(1 : ℤ)⟧' := by
    rw [← Functor.map_comp, ← Functor.map_comp, j.hom.comm₁]
  refine ⟨?_, ?_, ?_⟩
  · exact ex_of_iso (j.hom.hom₁ i) (j.hom.hom₂ i) (j.hom.hom₃ i)
      (congrArg (fun w => w i) j.hom.comm₁) (congrArg (fun w => w i) j.hom.comm₂) (hD i).1
  · exact ex_of_iso (j.hom.hom₂ i) (j.hom.hom₃ i) ((j.hom.hom₁⟦(1 : ℤ)⟧') i)
      (congrArg (fun w => w i) j.hom.comm₂) (congrArg (fun w => w i) j.hom.comm₃) (hD i).2.1
  · exact ex_of_iso (j.hom.hom₃ i) ((j.hom.hom₁⟦(1 : ℤ)⟧') i) ((j.hom.hom₂⟦(1 : ℤ)⟧') i)
      (congrArg (fun w => w i) j.hom.comm₃) (congrArg (fun w => w i) sqShift) (hD i).2.2

theorem contractible_isExact (A : Chrom) :
    IsExactTriangle (contractibleTriangle A) := fun i => by
  have vanish := eq_zero_of_isZero (isZero_zero Chrom) i
  refine ⟨fun a => ⟨fun _ => ⟨a, rfl⟩, fun _ => vanish _⟩,
    fun o => ⟨fun _ => ⟨0, (vanish _).trans (vanish _).symm⟩, fun _ => rfl⟩, fun a => ?_⟩
  have shiftId (b : (A⟦(1 : ℤ)⟧) i) :
      (((shiftFunctor Chrom (1 : ℤ)).map (𝟙 A)) i).hom b = b := by
    rw [CategoryTheory.Functor.map_id]
    rfl
  constructor
  · intro ha
    refine ⟨0, ?_⟩
    rw [map_zero]
    exact ((shiftId a).symm.trans ha).symm
  · rintro ⟨o, ho⟩
    have ha : a = 0 := by
      rw [← ho, vanish o]
      exact map_zero _
    exact (shiftId a).trans ha

theorem isExact_rotate_iff (D : Triangle Chrom) :
    IsExactTriangle D ↔ IsExactTriangle D.rotate := by
  have transport (k l : ZMod 2) (hkl : k = l) (hk : Ex (D.mor₁ k) (D.mor₂ k)) :
      Ex (D.mor₁ l) (D.mor₂ l) := by
    subst hkl
    exact hk
  refine ⟨fun hD i => ⟨(hD i).2.1, ?_, ?_⟩, fun hD i => ⟨?_, (hD i).1, ?_⟩⟩
  · change Ex (D.mor₃ i) (-((D.mor₁⟦(1 : ℤ)⟧') i))
    exact ex_neg_right.2 (hD i).2.2
  · change Ex (-((D.mor₁⟦(1 : ℤ)⟧') i)) ((D.mor₂⟦(1 : ℤ)⟧') i)
    exact ex_neg_left.2 (hD (i + (1 : ℤ) • (1 : ZMod 2))).1
  · have prev : Ex (-((D.mor₁⟦(1 : ℤ)⟧') (i - (1 : ℤ) • (1 : ZMod 2))))
        ((D.mor₂⟦(1 : ℤ)⟧') (i - (1 : ℤ) • (1 : ZMod 2))) :=
      (hD (i - (1 : ℤ) • (1 : ZMod 2))).2.2
    exact transport (i - (1 : ℤ) • (1 : ZMod 2) + (1 : ℤ) • 1) i (sub_add_cancel _ _)
      (ex_neg_left.1 prev)
  · have here : Ex (D.mor₃ i) (-((D.mor₁⟦(1 : ℤ)⟧') i)) := (hD i).2.1
    exact ex_neg_right.1 here

instance : Pretriangulated Chrom where
  distinguishedTriangles := {D | IsExactTriangle D}
  isomorphic_distinguished _ hD _ j := isExact_of_iso j hD
  contractible_distinguished A := contractible_isExact A
  distinguished_cocone_triangle u := ⟨coneObj u, coneMor₂ u, coneMor₃ u, cone_isExact u⟩
  rotate_distinguished_triangle D := isExact_rotate_iff D
  complete_distinguished_triangle_morphism D D' hD hD' p q hpq := by
    have exD : IsExactTriangle D := hD
    have exD' : IsExactTriangle D' := hD'
    have sqShift : D.mor₁⟦(1 : ℤ)⟧' ≫ q⟦(1 : ℤ)⟧' = p⟦(1 : ℤ)⟧' ≫ D'.mor₁⟦(1 : ℤ)⟧' := by
      rw [← Functor.map_comp, ← Functor.map_comp, hpq]
    have pieces (i : ZMod 2) : ∃ w : D.obj₃ i ⟶ D'.obj₃ i,
        D.mor₂ i ≫ w = q i ≫ D'.mor₂ i ∧ D.mor₃ i ≫ (p⟦(1 : ℤ)⟧') i = w ≫ D'.mor₃ i :=
      fill (p i) (q i) ((p⟦(1 : ℤ)⟧') i) ((q⟦(1 : ℤ)⟧') i)
        (exD i).1 (exD i).2.1 (exD i).2.2 (exD' i).1 (exD' i).2.1 (exD' i).2.2
        (congrArg (fun m => m i) hpq) (congrArg (fun m => m i) sqShift)
    choose w hw using pieces
    exact ⟨w, GradedObject.hom_ext _ _ fun t => (hw t).1,
      GradedObject.hom_ext _ _ fun t => (hw t).2⟩


def e (k : Fin 3) : R := Pi.single k 1

def heightIdx (n : ℕ) : Fin 3 := ⟨min n 3 - 1, by omega⟩

def heightSub (n : ℕ) : Submodule R R :=
  if n = 0 then ⊥ else Submodule.span R {e (heightIdx n)}

def morava (n : ℕ) : Chrom := fun i =>
  ModuleCat.of R ↥(if i = 0 then heightSub n else ⊥)

theorem e_mul_e (k l : Fin 3) :
    e k * e l = if k = l then e l else 0 := by
  funext a
  simp only [Pi.mul_apply, Pi.single_apply, e]
  split_ifs <;> simp_all

theorem morava_mem (n : ℕ) (i : ZMod 2) (y : ↥(if i = 0 then heightSub n else ⊥)) :
    (y : R) ∈ heightSub n := by
  have below : (if i = 0 then heightSub n else ⊥) ≤ heightSub n := by
    split_ifs <;> first | exact le_rfl | exact bot_le
  exact below y.2

theorem e_smul_morava (n : ℕ) (i : ZMod 2) (k : Fin 3) (y : morava n i) :
    e k • y = if n ≠ 0 ∧ k = heightIdx n then y else 0 := by
  have hy := morava_mem n i y
  by_cases hn : n = 0
  · simp only [heightSub, if_pos hn, Submodule.mem_bot] at hy
    have hy0 : y = 0 := Subtype.ext hy
    simp [hy0]
  · simp only [heightSub, if_neg hn] at hy
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hy
    have hprod : e k * y.1 = a * (e k * e (heightIdx n)) := by
      rw [← ha, smul_eq_mul, mul_left_comm]
    by_cases hk : k = heightIdx n
    · rw [if_pos ⟨hn, hk⟩]
      apply Subtype.ext
      show e k * y.1 = y.1
      rw [hprod, hk, e_mul_e, if_pos rfl]
      exact ha
    · rw [if_neg (fun both => hk both.2)]
      apply Subtype.ext
      show e k * y.1 = 0
      rw [hprod, e_mul_e, if_neg hk, mul_zero]

theorem smul_id_apply (M : VectR) (a : R) (m : M) :
    (a • 𝟙 M).hom m = a • m := rfl

theorem id_tensor_smul {M N P : VectR} (a : R) (u : N ⟶ P) :
    (𝟙 M ⊗ₘ (a • u)) = ((a • 𝟙 M) ⊗ₘ u) := by
  rw [id_tensorHom, MonoidalLinear.whiskerLeft_smul, tensorHom_def,
    MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp]

theorem whiskerLeft_eq_zero
    (M : Chrom) {P Q : Chrom} (u : P ⟶ Q) (a : R)
    (killM : ∀ i, a • 𝟙 (M i) = 0)
    (divU : ∀ i, ∃ w : P i ⟶ Q i, u i = a • w) :
    M ◁ u = 0 := by
  have atDeg (i : ZMod 2) :
      GradedObject.Monoidal.tensorHom (𝟙 M) u i = 0 := by
    apply GradedObject.Monoidal.tensorObj_ext <;> intro k l hkl
    have vanish : (𝟙 (M k) ⊗ₘ u l) = 0 := by
      obtain ⟨w, hw⟩ := divU l
      rw [hw, id_tensor_smul, killM, tensorHom_def,
        MonoidalPreadditive.zero_whiskerRight, zero_comp]
    rw [GradedObject.Monoidal.ι_tensorHom,
      comp_zero]
    change (𝟙 (M k) ⊗ₘ u l) ≫ _ = 0
    rw [vanish, zero_comp]
  funext i
  exact atDeg i

theorem whiskerLeft_smul_eq
    (M : Chrom) {P Q : Chrom} (u v : P ⟶ Q) (a : R)
    (fixM : ∀ i, a • 𝟙 (M i) = 𝟙 (M i))
    (huv : ∀ i, u i = a • v i) :
    M ◁ u = M ◁ v := by
  have atDeg (i : ZMod 2) :
      GradedObject.Monoidal.tensorHom (𝟙 M) u i =
        GradedObject.Monoidal.tensorHom (𝟙 M) v i := by
    apply GradedObject.Monoidal.tensorObj_ext <;> intro k l hkl
    have same : (𝟙 (M k) ⊗ₘ u l) = (𝟙 (M k) ⊗ₘ v l) := by
      rw [huv, id_tensor_smul, fixM]
    iterate 2 rw [GradedObject.Monoidal.ι_tensorHom]
    change (𝟙 (M k) ⊗ₘ u l) ≫ _ = (𝟙 (M k) ⊗ₘ v l) ≫ _
    rw [same]
  funext i
  exact atDeg i

theorem e_smul_id_morava_self
    (n : ℕ) (hn : n ≠ 0) (i : ZMod 2) :
    e (heightIdx n) • 𝟙 (morava n i) =
      𝟙 (morava n i) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  have fixed : e (heightIdx n) • y = y :=
    (e_smul_morava n i _ y).trans (if_pos ⟨hn, rfl⟩)
  exact (smul_id_apply _ _ y).trans fixed

theorem e_smul_id_morava_other
    (n : ℕ) (k : Fin 3)
    (hk : ¬ (n ≠ 0 ∧ k = heightIdx n)) (i : ZMod 2) :
    e k • 𝟙 (morava n i) = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  have killed : e k • y = 0 :=
    (e_smul_morava n i k y).trans (if_neg hk)
  exact (smul_id_apply _ _ y).trans killed

theorem isMul_comp_left {L M N : Chrom}
    (u : L ⟶ M) (v : M ⟶ N) (a : R)
    (hv : ∀ i, ∃ w : M i ⟶ N i, v i = a • w) :
    ∀ i, ∃ w : L i ⟶ N i, (u ≫ v) i = a • w := by
  intro i
  obtain ⟨w, hw⟩ := hv i
  refine ⟨u i ≫ w, ?_⟩
  change u i ≫ v i = a • (u i ≫ w)
  rw [hw, Linear.comp_smul]

def per (A : Chrom) (k : ℤ)
    (hk : k • (1 : ZMod 2) = 0) :
    A⟦k⟧ ≅ A :=
  GradedObject.isoMk _ _ fun i => eqToIso (by
    change A (i + k • (1 : ZMod 2)) = A i
    rw [hk, add_zero])

def perAt (A : Chrom) (k : ℤ)
    (hk : k • (1 : ZMod 2) = 0) (l : Fin 3) :
    A⟦k⟧ ⟶ A := fun i =>
  e l • (per A k hk).hom i

theorem perAt_isMul (A : Chrom) (k : ℤ)
    (hk : k • (1 : ZMod 2) = 0) (l : Fin 3) (i : ZMod 2) :
    ∃ w : (A⟦k⟧) i ⟶ A i, perAt A k hk l i = e l • w :=
  ⟨(per A k hk).hom i, rfl⟩

theorem isVSelfMap_perAt (A : Chrom) (k : ℤ)
    (hk : k • (1 : ZMod 2) = 0) (n : ℕ)
    (lo : 1 ≤ n) (hi : n ≤ 2) :
    IsVSelfMap morava n (perAt A k hk (heightIdx n)) := by
  have npos : n ≠ 0 := by omega
  have asIso : morava n ◁ perAt A k hk (heightIdx n) = morava n ◁ (per A k hk).hom :=
    whiskerLeft_smul_eq _ _ _ _
      (e_smul_id_morava_self n npos) (fun _ => rfl)
  have shifted (q : ℤ) : ∀ i, ∃ w, ((perAt A k hk (heightIdx n))⟦q⟧') i =
      e (heightIdx n) • w := fun i =>
    ⟨(per A k hk).hom (i + q • (1 : ZMod 2)), by
      rw [GradedObject.shiftFunctor_map_apply]
      rfl⟩
  refine ⟨fun s => ?bij, fun m hne => ⟨1, fun s z => ?nil⟩⟩
  case bij =>
    rw [asIso]
    exact ⟨fun a b hab => (cancel_mono _).1 hab,
      fun b => ⟨b ≫ inv (morava n ◁ (per A k hk).hom), by simp⟩⟩
  case nil =>
    have apart : ¬ (m ≠ 0 ∧ heightIdx n = heightIdx m) := by
      rintro ⟨mpos, hidx⟩
      simp only [heightIdx, Fin.mk.injEq] at hidx
      exact hne (by omega)
    have firstStep := Functor.ofSequence_map_homOfLE_succ
      (selfMapTelescopeMap (perAt A k hk (heightIdx n))) 0
    have sameArrow : (homOfLE (Nat.zero_le 1) : (0 : ℕ) ⟶ 1) =
        homOfLE (Nat.le_add_right 0 1) := rfl
    rw [sameArrow, firstStep]
    rw [whiskerLeft_eq_zero (morava m) _ (e (heightIdx n))
      (e_smul_id_morava_other m _ apart) ?_, comp_zero]
    exact isMul_comp_left _ _ _
      (isMul_comp_left _ _ _ (shifted (-(((0 + 1 : ℕ) : ℤ) * k))))


theorem two_isMul (i : ZMod 2) :
    ∃ w : (𝟙_ Chrom) i ⟶ (𝟙_ Chrom) i,
      ((((2 : ℕ) : ℤ) ^ (1 : ℕ)) • 𝟙 (𝟙_ Chrom)) i =
        (0 : R) • w := by
  have char2 : ((((2 : ℕ) : ℤ) ^ (1 : ℕ) : ℤ) : R) = 0 := by decide
  refine ⟨𝟙 _, ?_⟩
  rw [zero_smul]
  ext y
  change (((2 : ℕ) : ℤ) ^ (1 : ℕ)) • y = 0
  rw [← Int.cast_smul_eq_zsmul R, char2, zero_smul]

def moore2 :
    MooreSpectrum Chrom 2 1 where
  obj := coneObj
    ((((2 : ℕ) : ℤ) ^ 1) • 𝟙 (𝟙_ Chrom))
  incl := coneMor₂ _
  bdry := coneMor₃ _
  distinguished := cone_isExact _

theorem eight_even : (8 : ℤ) • (1 : ZMod 2) = 0 := by
  rw [zsmul_one]
  rfl

theorem oneNinetyTwo_even : (192 : ℤ) • (1 : ZMod 2) = 0 := by
  rw [zsmul_one]
  rfl

def v14 : moore2.obj⟦(8 : ℤ)⟧ ⟶ moore2.obj :=
  perAt moore2.obj 8 eight_even (heightIdx 1)

def m14 :
    MooreSpectrumM14 morava where
  moore := moore2
  v := v14
  isVSelfMap :=
    isVSelfMap_perAt _ _ _ 1
      le_rfl (by norm_num)
  obj := coneObj v14
  incl := coneMor₂ _
  bdry := coneMor₃ _
  distinguished := cone_isExact _

def v2 : m14.obj⟦(192 : ℤ)⟧ ⟶ m14.obj :=
  perAt m14.obj 192 oneNinetyTwo_even (heightIdx 2)

def m14V2 : m14.V2SelfMap where
  v := v2
  isVSelfMap :=
    isVSelfMap_perAt _ _ _ 2
      (by norm_num) le_rfl

def m1432 :
    MooreSpectrumM1432 morava where
  toM14 := m14
  v₂ := m14V2
  obj := coneObj v2
  incl := coneMor₂ _
  bdry := coneMor₃ _
  distinguished := cone_isExact _


def gv0 :
    (𝟙_ Chrom)⟦vSelfMapDegree 2 0 1⟧ ⟶
      𝟙_ Chrom :=
  (shiftFunctorZero' Chrom (vSelfMapDegree 2 0 1)
    (by simp [vSelfMapDegree])).hom.app _ ≫
      ((((2 : ℕ) : ℤ) ^ (1 : ℕ)) •
        𝟙 (𝟙_ Chrom))

def gX1 : Chrom := coneObj gv0

def gv1 :
    gX1⟦vSelfMapDegree 2 1 4⟧ ⟶
      gX1 :=
  perAt gX1 (vSelfMapDegree 2 1 4)
    (by
      rw [show vSelfMapDegree 2 1 4 = 8 by decide]
      exact eight_even)
    (heightIdx 1)

def gX2 : Chrom := coneObj gv1

def gv2 :
    gX2⟦vSelfMapDegree 2 2 32⟧ ⟶
      gX2 :=
  perAt gX2 (vSelfMapDegree 2 2 32)
    (by
      rw [show vSelfMapDegree 2 2 32 = 192 by decide]
      exact oneNinetyTwo_even)
    (heightIdx 2)

def gX3 : Chrom := coneObj gv2

def gObj : Fin 4 → Chrom
  | ⟨0, _⟩ => 𝟙_ Chrom
  | ⟨1, _⟩ => gX1
  | ⟨2, _⟩ => gX2
  | ⟨3, _⟩ => gX3

def generalizedMoore :
    GeneralizedMooreSpectrum morava 2
      ![(1 : ℕ+), 4, 32] where
  obj := gObj
  base := Iso.refl _
  v j := match j with
    | ⟨0, _⟩ => gv0
    | ⟨1, _⟩ => gv1
    | ⟨2, _⟩ => gv2
  incl j := match j with
    | ⟨0, _⟩ => coneMor₂ gv0
    | ⟨1, _⟩ => coneMor₂ gv1
    | ⟨2, _⟩ => coneMor₂ gv2
  bdry j := match j with
    | ⟨0, _⟩ => coneMor₃ gv0
    | ⟨1, _⟩ => coneMor₃ gv1
    | ⟨2, _⟩ => coneMor₃ gv2
  distinguished j := match j with
    | ⟨0, _⟩ => cone_isExact gv0
    | ⟨1, _⟩ => cone_isExact gv1
    | ⟨2, _⟩ => cone_isExact gv2
  v_zero _ := by
    change (shiftFunctorZero' Chrom _ _).inv.app _ ≫
      gv0 = _
    simp only [Iso.inv_hom_id_app_assoc, gv0]
    rfl
  isVSelfMap j hj := match j, hj with
    | ⟨0, _⟩, h => absurd rfl h
    | ⟨1, _⟩, _ =>
      isVSelfMap_perAt _ _ _ 1
        le_rfl (by norm_num)
    | ⟨2, _⟩, _ =>
      isVSelfMap_perAt _ _ _ 2
        (by norm_num) le_rfl


theorem not_isZero_of_ne_zero {A : Chrom} (i : ZMod 2) (a : A i) (ha : a ≠ 0) :
    ¬ IsZero A := fun hA =>
  ha (eq_zero_of_isZero hA i a)

def coneClass {A B : Chrom} (u : A ⟶ B)
    (i : ZMod 2) (b : B i) :
    coneObj u i :=
  ((Submodule.mkQ (LinearMap.range (u i).hom) b, 0) :
    (B i ⧸ LinearMap.range (u i).hom) ×
      LinearMap.ker ((u⟦(1 : ℤ)⟧') i).hom)

theorem smul_coneClass {A B : Chrom} (u : A ⟶ B)
    (i : ZMod 2) (b : B i) (c : R) (hb : c • b = b) :
    c • coneClass u i b = coneClass u i b := by
  refine Prod.ext ?_ (smul_zero c)
  change c • Submodule.mkQ _ b =
    Submodule.mkQ _ b
  rw [← map_smul, hb]

theorem coneClass_ne_zero {A B : Chrom} (u : A ⟶ B)
    (i : ZMod 2) (a c : R) (hca : c * a = 0)
    (hu : ∃ w : A i ⟶ B i, u i = a • w)
    (b : B i) (hb : c • b = b) (hb0 : b ≠ 0) :
    coneClass u i b ≠ 0 := by
  intro isZ
  obtain ⟨w, hw⟩ := hu
  have inQuot : Submodule.mkQ (LinearMap.range (u i).hom) b = 0 := congrArg Prod.fst isZ
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at inQuot
  obtain ⟨z, hz⟩ := inQuot
  have gone : c • (a • w.hom z) = 0 := by rw [smul_smul, hca, zero_smul]
  refine hb0 ?_
  rw [← hb, ← hz, hw]
  exact gone

def unitTop : (𝟙_ Chrom) 0 :=
  (GradedObject.Monoidal.tensorUnit₀
    (I := ZMod 2) (C := VectR)).inv.hom (e 2)

theorem e_two_smul_unitTop :
    e 2 • unitTop = unitTop := by
  have idem : e 2 * e 2 = e 2 := (e_mul_e 2 2).trans (if_pos rfl)
  unfold unitTop
  rw [← map_smul, smul_eq_mul, idem]

theorem unitTop_ne_zero : unitTop ≠ 0 := by
  intro isZ
  have back : (GradedObject.Monoidal.tensorUnit₀
      (I := ZMod 2) (C := VectR)).hom.hom unitTop = e 2 :=
    congrArg (fun w => w.hom (e 2))
      (GradedObject.Monoidal.tensorUnit₀
        (I := ZMod 2) (C := VectR)).inv_hom_id
  have image := congrArg
    (GradedObject.Monoidal.tensorUnit₀
      (I := ZMod 2) (C := VectR)).hom.hom isZ
  rw [map_zero] at image
  have coord := congrFun (back.symm.trans image) 2
  simp [e] at coord
  exact absurd coord (by decide)

theorem e_two_mul_e_heightIdx_one : e 2 * e (heightIdx 1) = 0 :=
  (e_mul_e 2 (heightIdx 1)).trans (if_neg (by decide))

theorem e_two_mul_e_heightIdx_two : e 2 * e (heightIdx 2) = 0 :=
  (e_mul_e 2 (heightIdx 2)).trans (if_neg (by decide))

theorem moore2_not_isZero :
    ¬ IsZero moore2.obj :=
  not_isZero_of_ne_zero 0
    (coneClass _ 0 unitTop)
    (coneClass_ne_zero _ 0 0 (e 2)
      (mul_zero _) (two_isMul 0) _
      e_two_smul_unitTop unitTop_ne_zero)

def m14Top :
    m14.obj 0 :=
  coneClass v14 0
    (coneClass _ 0 unitTop)

theorem e_two_smul_m14Top :
    e 2 • m14Top = m14Top :=
  smul_coneClass v14 0 _ _
    (smul_coneClass _ 0 _ _
      e_two_smul_unitTop)

theorem m14Top_ne_zero :
    m14Top ≠ 0 :=
  coneClass_ne_zero v14 0 _ (e 2)
    e_two_mul_e_heightIdx_one
    (perAt_isMul _ _ _ _ 0) _
    (smul_coneClass _ 0 _ _
      e_two_smul_unitTop)
    (coneClass_ne_zero _ 0 0 (e 2)
      (mul_zero _) (two_isMul 0) _
      e_two_smul_unitTop unitTop_ne_zero)

theorem m14_obj_not_isZero :
    ¬ IsZero m14.obj := fun hz =>
  m14Top_ne_zero (eq_zero_of_isZero hz 0 m14Top)

theorem m1432_obj_not_isZero :
    ¬ IsZero m1432.obj :=
  not_isZero_of_ne_zero (A := coneObj v2) 0
    (coneClass v2 0 m14Top)
    (coneClass_ne_zero v2 0 _ (e 2)
      e_two_mul_e_heightIdx_two
      (perAt_isMul _ _ _ _ 0) _
      e_two_smul_m14Top m14Top_ne_zero)

theorem gv0_isMul (i : ZMod 2) :
    ∃ w, gv0 i = (0 : R) • w := by
  obtain ⟨w, hw⟩ := two_isMul i
  exact ⟨_ ≫ w, by rw [show gv0 i = _ ≫ _ from rfl, hw, Linear.comp_smul]⟩

def gTop1 :
    gX1 0 :=
  coneClass gv0 0 unitTop

theorem e_two_smul_gTop1 : e 2 • gTop1 = gTop1 :=
  smul_coneClass _ 0 _ _ e_two_smul_unitTop

theorem gTop1_ne_zero :
    gTop1 ≠ 0 :=
  coneClass_ne_zero _ 0 0 (e 2)
    (mul_zero _) (gv0_isMul 0) _
    e_two_smul_unitTop unitTop_ne_zero

def gTop2 :
    gX2 0 :=
  coneClass gv1 0 gTop1

theorem e_two_smul_gTop2 : e 2 • gTop2 = gTop2 :=
  smul_coneClass gv1 0 _ _ e_two_smul_gTop1

theorem gTop2_ne_zero :
    gTop2 ≠ 0 :=
  coneClass_ne_zero gv1 0 _ (e 2)
    e_two_mul_e_heightIdx_one
    (perAt_isMul _ _ _ _ 0) _
    e_two_smul_gTop1 gTop1_ne_zero

theorem gX3_not_isZero :
    ¬ IsZero gX3 :=
  not_isZero_of_ne_zero (A := coneObj gv2) 0
    (coneClass gv2 0 gTop2)
    (coneClass_ne_zero gv2 0 _ (e 2)
      e_two_mul_e_heightIdx_two
      (perAt_isMul _ _ _ _ 0) _
      e_two_smul_gTop2 gTop2_ne_zero)

theorem generalizedMoore_last_not_isZero :
    ¬ IsZero (generalizedMoore.obj (Fin.last 3)) := by
  change ¬ IsZero gX3
  exact gX3_not_isZero

end HT.Witnesses.AlgebraicTopology.Spectrum.Moore.Generalized

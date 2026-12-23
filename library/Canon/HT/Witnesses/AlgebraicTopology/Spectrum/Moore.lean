import Canon.AlgebraicTopology.Spectrum.Moore
import Canon.AlgebraicTopology.Spectrum.Moore.Sanity
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.Localization
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.CategoryTheory.GradedObject.Monoidal
import Mathlib.CategoryTheory.GradedObject.Single
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Pi
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection


open CategoryTheory
open Limits MonoidalCategory
open CategoryTheory.Pretriangulated

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Moore

abbrev Ch : Type 1 :=
  CochainComplex (ModuleCat.{0} ℤ) ℤ

abbrev Q :
    Ch ⥤ HomotopyCategory (ModuleCat.{0} ℤ)
      (ComplexShape.up ℤ) :=
  HomotopyCategory.quotient _ _

abbrev hEq : MorphismProperty Ch :=
  HomologicalComplex.homotopyEquivalences _ _

def whiskerLeftHomotopy (M : Ch) {P P' : Ch} {u v : P ⟶ P'}
    (H : Homotopy u v) : Homotopy (M ◁ u) (M ◁ v) :=
  HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 M) H _ _

def whiskerRightHomotopy {P P' : Ch} {u v : P ⟶ P'}
    (H : Homotopy u v) (M : Ch) : Homotopy (u ▷ M) (v ▷ M) :=
  HomologicalComplex.mapBifunctorMapHomotopy₁ H (𝟙 M) _ _

instance : hEq.IsMonoidal where
  whiskerLeft M _ _ _ hw := by
    obtain ⟨e, rfl⟩ := hw
    refine ⟨⟨M ◁ e.hom, M ◁ e.inv, ?_, ?_⟩, rfl⟩
    · refine (Homotopy.ofEq ?_).trans
        ((whiskerLeftHomotopy M e.homotopyHomInvId).trans (Homotopy.ofEq ?_))
      · exact (whiskerLeft_comp _ _ _).symm
      · exact whiskerLeft_id _ _
    · refine (Homotopy.ofEq ?_).trans
        ((whiskerLeftHomotopy M e.homotopyInvHomId).trans (Homotopy.ofEq ?_))
      · exact (whiskerLeft_comp _ _ _).symm
      · exact whiskerLeft_id _ _
  whiskerRight _ hw M := by
    obtain ⟨e, rfl⟩ := hw
    refine ⟨⟨e.hom ▷ M, e.inv ▷ M, ?_, ?_⟩, rfl⟩
    · refine (Homotopy.ofEq ?_).trans
        ((whiskerRightHomotopy e.homotopyHomInvId M).trans (Homotopy.ofEq ?_))
      · exact (comp_whiskerRight _ _ _).symm
      · exact id_whiskerRight _ _
    · refine (Homotopy.ofEq ?_).trans
        ((whiskerRightHomotopy e.homotopyInvHomId M).trans (Homotopy.ofEq ?_))
      · exact (comp_whiskerRight _ _ _).symm
      · exact id_whiskerRight _ _

abbrev KAb : Type 1 :=
  LocalizedMonoidal Q hEq (Iso.refl (Q.obj (𝟙_ Ch)))

instance : HasZeroObject KAb :=
  inferInstanceAs
    (HasZeroObject
      (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)))

instance : Preadditive KAb :=
  inferInstanceAs
    (Preadditive
      (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)))

instance : HasShift KAb ℤ :=
  inferInstanceAs
    (HasShift
      (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) ℤ)

instance (k : ℤ) :
    (shiftFunctor KAb k).Additive :=
  inferInstanceAs
    (shiftFunctor
      (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) k).Additive

instance : Pretriangulated KAb :=
  inferInstanceAs
    (Pretriangulated
      (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)))

abbrev deg0 (A : ModuleCat.{0} ℤ) : Ch :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj A

abbrev ofAb (A : Type) [AddCommGroup A] : ModuleCat.{0} ℤ :=
  ModuleCat.of ℤ A

def pointEquiv (N : ModuleCat.{0} ℤ) :
    N ≃+ (𝟙_ (ModuleCat.{0} ℤ) ⟶ N) where
  toFun x := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ N x)
  invFun φ := φ.hom (1 : ℤ)
  left_inv x := by
    refine (LinearMap.toSpanSingleton_apply ℤ N x 1).trans ?_
    exact N.isModule.one_smul x
  right_inv φ := by
    ext
    exact N.isModule.one_smul _
  map_add' x y := by
    ext
    simp

def singleEquiv (N : ModuleCat.{0} ℤ) :
    (𝟙_ (ModuleCat.{0} ℤ) ⟶ N) ≃+ (𝟙_ Ch ⟶ deg0 N) :=
  AddEquiv.ofBijective
    ((HomologicalComplex.single
      (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).mapAddHom
        (X := 𝟙_ (ModuleCat.{0} ℤ))
        (Y := N))
    (by
      refine ⟨fun φ ψ hφψ => ?_, fun γ => ?_⟩
      · exact (HomologicalComplex.single (ModuleCat.{0} ℤ)
          (ComplexShape.up ℤ) 0).map_injective hφψ
      · exact (HomologicalComplex.single (ModuleCat.{0} ℤ)
          (ComplexShape.up ℤ) 0).map_surjective γ)

theorem eq_of_homotopy_deg0 {N : ModuleCat.{0} ℤ} {a b : 𝟙_ Ch ⟶ deg0 N}
    (H : Homotopy a b) : a = b := by
  -- Both components of the homotopy that could matter touch a zero module.
  have hsrc : H.hom 1 0 = 0 :=
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
      (𝟙_ (ModuleCat.{0} ℤ)) (1 : ℤ) (by decide)).eq_of_src _ _
  have htgt : H.hom 0 (-1) = 0 :=
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
      N (-1) (by decide)).eq_of_tgt _ _
  refine HomologicalComplex.hom_ext _ _ fun j => ?_
  rcases eq_or_ne j 0 with rfl | hj
  · rw [H.comm 0, dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl),
      hsrc, htgt, comp_zero, zero_comp, zero_add, zero_add]
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj).eq_of_src _ _

def kHomEquiv (N : ModuleCat.{0} ℤ) :
    (𝟙_ Ch ⟶ deg0 N) ≃+ (Q.obj (𝟙_ Ch) ⟶ Q.obj (deg0 N)) :=
  AddEquiv.ofBijective
    (Q.mapAddHom (X := 𝟙_ Ch) (Y := deg0 N))
    ⟨fun _ _ heq => eq_of_homotopy_deg0 (HomotopyCategory.homotopyOfEq _ _ heq),
      Functor.map_surjective _⟩

theorem subsingleton_hom_shift (m : ℤ) (hm : m ≠ 0)
    (N : ModuleCat.{0} ℤ) : Subsingleton ((𝟙_ Ch)⟦m⟧ ⟶ deg0 N) := by
  refine ⟨fun φ ψ => HomologicalComplex.hom_ext _ _ fun j => ?_⟩
  rcases eq_or_ne j 0 with rfl | hj
  · refine IsZero.eq_of_src ?_ _ _
    exact HomologicalComplex.isZero_single_obj_X
      (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{0} ℤ)) (0 + m) (by simpa using hm)
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj).eq_of_tgt _ _

def emObject (B : Type) [AddCommGroup B] :
    EilenbergMacLaneObject KAb B where
  obj := Q.obj (deg0 (ofAb B))
  homotopyZero :=
    ((pointEquiv (ofAb B)).trans
      ((singleEquiv _).trans (kHomEquiv _))).symm
  subsingleton_homotopy k hk := by
    have vanish : ∀ c : (Q.obj (𝟙_ Ch))⟦k⟧ ⟶ Q.obj (deg0 (ofAb B)), c = 0 := by
      intro c
      let σ := (Q.commShiftIso k).app (𝟙_ Ch)
      obtain ⟨φ, hφ⟩ := Q.map_surjective (σ.hom ≫ c)
      have hφ0 : φ = 0 := (subsingleton_hom_shift k hk _).elim _ _
      rw [← cancel_epi σ.hom, ← hφ, hφ0, Functor.map_zero, comp_zero]
    refine ⟨fun x y => ?_⟩
    exact (vanish x).trans (vanish y).symm

def emRat : EilenbergMacLaneObject KAb ℚ :=
  emObject ℚ

def ratUnit :
    𝟙_ Ch ⟶ deg0 (ofAb ℚ) :=
  singleEquiv (ofAb ℚ)
    (pointEquiv (ofAb ℚ) 1)

theorem emRat_unit :
    emRat.unit = Q.map ratUnit :=
  rfl

def ratModIntMoore :
    RatModIntMooreSpectrum KAb emRat where
  obj :=
    (CochainComplex.mappingCone.triangleh ratUnit).obj₃
  quot :=
    (CochainComplex.mappingCone.triangleh ratUnit).mor₂
  bdry :=
    (CochainComplex.mappingCone.triangleh ratUnit).mor₃
  distinguished := by
    rw [emRat_unit]
    refine HomotopyCategory.mappingCone_triangleh_distinguished ratUnit


abbrev KH : Type 1 :=
  HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)

def sigmaEvalIsColimit (G : ℕ → Ch) (p : ℤ) :
    IsColimit ((HomologicalComplex.eval _ _ p).mapCocone
      (colimit.cocone (Discrete.functor G))) :=
  isColimitOfPreserves _ <| colimit.isColimit _

def sigmaHomotopyHom {G : ℕ → Ch} {Z : Ch}
    (s : ∀ n p q, (G n).X p ⟶ Z.X q) (p q : ℤ) :
    (∐ G).X p ⟶ Z.X q :=
  (sigmaEvalIsColimit G p).desc ⟨Z.X q, Discrete.natTrans fun m => s m.as p q⟩

theorem ι_sigmaHomotopyHom {G : ℕ → Ch} {Z : Ch}
    (s : ∀ n p q, (G n).X p ⟶ Z.X q) (p q : ℤ) (n : ℕ) :
    (Sigma.ι G n).f p ≫ sigmaHomotopyHom s p q = s n p q :=
  (sigmaEvalIsColimit G p).fac _ ⟨n⟩

theorem sigma_hom_ext {G : ℕ → Ch} {N : ModuleCat.{0} ℤ} {p : ℤ}
    {u v : (∐ G).X p ⟶ N}
    (huv : ∀ n, (Sigma.ι G n).f p ≫ u = (Sigma.ι G n).f p ≫ v) : u = v := by
  refine (sigmaEvalIsColimit G p).hom_ext ?_
  rintro ⟨m⟩
  exact huv m

def sigmaHomotopy {G : ℕ → Ch} {Z : Ch} (u v : ∐ G ⟶ Z)
    (H : ∀ n, Homotopy (Sigma.ι G n ≫ u) (Sigma.ι G n ≫ v)) :
    Homotopy u v where
  hom := sigmaHomotopyHom fun m => (H m).hom
  zero p q hpq := by
    refine sigma_hom_ext fun m => ?_
    rw [ι_sigmaHomotopyHom, (H m).zero p q hpq, comp_zero]
  comm p := by
    refine sigma_hom_ext fun m => ?_
    have key := (H m).comm p
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (p - 1) p from sub_add_cancel p 1)] at key ⊢
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at key
    rw [key, Preadditive.comp_add, Preadditive.comp_add,
      ← Category.assoc, HomologicalComplex.Hom.comm, Category.assoc,
      ι_sigmaHomotopyHom, reassoc_of% ι_sigmaHomotopyHom]

def sigmaIsColimit (G : ℕ → Ch) :
    IsColimit
      (Cofan.mk (Q.obj (∐ G)) fun n => Q.map (Sigma.ι G n) :
        Cofan fun n => (Q.obj (G n) : KH)) :=
  Cofan.IsColimit.mk _
    (fun s => Q.map (Sigma.desc fun m => (Q.map_surjective (s.inj m)).choose))
    (fun s m => by
      refine (Q.map_comp _ _).symm.trans ?_
      rw [Sigma.ι_desc]
      exact (Q.map_surjective (s.inj m)).choose_spec)
    (fun s φ hφ => by
      obtain ⟨ψ, rfl⟩ := Q.map_surjective φ
      refine HomotopyCategory.eq_of_homotopy _ _
        (sigmaHomotopy _ _ fun m => HomotopyCategory.homotopyOfEq _ _ ?_)
      rw [Sigma.ι_desc, (Q.map_surjective (s.inj m)).choose_spec, Q.map_comp]
      exact hφ m)

instance (w : ℕ → KH) :
    HasColimit (Discrete.functor w) :=
  HasColimit.mk ⟨_, sigmaIsColimit fun m => (w m).as⟩

instance :
    HasCoproductsOfShape ℕ KH :=
  ⟨fun D => hasColimit_of_iso (Discrete.natIsoFunctor (F := D))⟩

instance :
    HasCoproductsOfShape ℕ KAb :=
  inferInstanceAs
    (HasCoproductsOfShape ℕ KH)


section Generic

variable {𝒯 : Type*} [Category* 𝒯] [Preadditive 𝒯]
  [HasZeroObject 𝒯] [HasShift 𝒯 ℤ] [∀ k : ℤ, (shiftFunctor 𝒯 k).Additive]
  [Pretriangulated 𝒯] [HasCoproductsOfShape ℕ 𝒯]

def telescopeOf {E : 𝒯} {r : ℤ} (φ : E⟦r⟧ ⟶ E) :
    SelfMapTelescope φ :=
  let T := Pretriangulated.distinguished_cocone_triangle
    (sequenceOneSubShift (selfMapTelescopeMap φ))
  { obj := T.choose
    incl m := Sigma.ι (fun n : ℕ => E⟦-((n : ℤ) * r)⟧) m ≫ T.choose_spec.choose
    isHomotopyColimit := ⟨T.choose_spec.choose_spec.choose, by
      have hdesc : Sigma.desc (fun m => Sigma.ι (fun n : ℕ => E⟦-((n : ℤ) * r)⟧) m ≫
          T.choose_spec.choose) = T.choose_spec.choose := by
        refine Sigma.hom_ext _ _ fun m => ?_
        simp
      rw [hdesc]
      exact T.choose_spec.choose_spec.choose_spec⟩ }

end Generic


def periodicComplex : Ch where
  X _ := ModuleCat.of ℤ ℤ
  d _ _ := 0

def periodicityHom :
    periodicComplex⟦(1 : ℤ)⟧ ⟶ periodicComplex where
  f _ := 𝟙 (ModuleCat.of ℤ ℤ)
  comm' p q _ := by
    simp only [periodicComplex, CochainComplex.shiftFunctor_obj_d', smul_zero]
    exact (Category.id_comp _).trans
      (Category.comp_id _).symm

abbrev periodicK : KAb :=
  Q.obj periodicComplex

def twoPeriodicity :
    periodicK⟦(1 : ℤ)⟧ ⟶ periodicK :=
  (2 : ℤ) •
    ((Q.commShiftIso (1 : ℤ)).inv.app periodicComplex ≫
      Q.map periodicityHom)

def periodicTelescope :
    SelfMapTelescope twoPeriodicity :=
  telescopeOf twoPeriodicity


theorem unit_endo_eq_zsmul (e : 𝟙_ KAb ⟶ 𝟙_ KAb) :
    ∃ k : ℤ, e = k • 𝟙 (𝟙_ KAb) := by
  have hpoint : pointEquiv (𝟙_ (ModuleCat.{0} ℤ)) (1 : ℤ) = 𝟙 _ := by
    ext
    simp [pointEquiv]
  -- Integers are identified with endomorphisms of the unit, the number one going to the identity.
  let Φ : ℤ ≃+ (𝟙_ KAb ⟶ 𝟙_ KAb) :=
    (pointEquiv (𝟙_ (ModuleCat.{0} ℤ))).trans
      ((singleEquiv _).trans (kHomEquiv _))
  have hΦ : Φ (1 : ℤ) = 𝟙 (𝟙_ KAb) := by
    change Q.map
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map
        (pointEquiv (𝟙_ (ModuleCat.{0} ℤ)) (1 : ℤ))) =
      𝟙 (Q.obj (𝟙_ Ch))
    rw [hpoint, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl
  obtain ⟨m, rfl⟩ := Φ.surjective e
  refine ⟨m, ?_⟩
  rw [← hΦ, ← map_zsmul, zsmul_eq_mul, mul_one, Int.cast_id]

theorem ratModIntMoore_not_isZero : ¬ IsZero ratModIntMoore.obj := by
  intro hzero
  -- Otherwise one half would be an integer.
  obtain ⟨m, hm⟩ := (Sanity.ratModInt_quot_eq_zero_iff ratModIntMoore unit_endo_eq_zsmul
    (1 / 2 : ℚ)).1 (hzero.eq_of_tgt _ _)
  have hrat : (2 : ℚ) * m = 1 := by
    rw [← hm]
    norm_num
  have hint : (2 : ℤ) * m = 1 := by exact_mod_cast hrat
  omega

theorem emRat_not_isZero : ¬ IsZero emRat.obj := by
  intro hzero
  have hone := emRat.homotopyZero.symm.injective
    (hzero.eq_of_tgt (emRat.homotopyZero.symm 1) (emRat.homotopyZero.symm 0))
  exact one_ne_zero hone


abbrev Vect3 : Type 1 :=
  ModuleCat.{0} (ZMod 3)

abbrev K1Mod : Type 1 :=
  GradedObjectWithShift (1 : ZMod 4) Vect3

instance : Preadditive K1Mod where
  homGroup V W := inferInstanceAs (AddCommGroup (∀ i, V i ⟶ W i))
  add_comp _ _ _ a b c := by
    refine GradedObject.hom_ext _ _ fun s => ?_
    exact Preadditive.add_comp _ _ _ (a s) (b s) (c s)
  comp_add _ _ _ a b c := by
    refine GradedObject.hom_ext _ _ fun s => ?_
    exact Preadditive.comp_add _ _ _ (a s) (b s) (c s)

instance : HasZeroObject K1Mod :=
  inferInstanceAs (HasZeroObject (GradedObject (ZMod 4) Vect3))

instance (k : ℤ) :
    (shiftFunctor K1Mod k).Additive :=
  ⟨fun {_ _ _ _} => by
    refine GradedObject.hom_ext _ _ fun s => ?_
    rw [GradedObject.shiftFunctor_map_apply]
    rfl⟩

instance :
    MonoidalCategory K1Mod :=
  GradedObject.monoidalCategory
    (I := ZMod 4) (C := Vect3)

instance :
    HasCoproductsOfShape ℕ K1Mod :=
  ⟨fun D => pi.hasColimit_of_hasColimit_comp_eval (C := fun _ : ZMod 4 => Vect3) (F := D)⟩

def Ex {A B C : Vect3} (f : A ⟶ B) (g : B ⟶ C) : Prop :=
  Function.Exact f.hom g.hom

theorem ex_of_iso {K L M K' L' M' : Vect3}
    {u : K ⟶ L} {v : L ⟶ M} {u' : K' ⟶ L'} {v' : L' ⟶ M'}
    (α : K ⟶ K') (β : L ⟶ L') (γ : M ⟶ M')
    [IsIso α] [IsIso β] [IsIso γ]
    (sqU : u ≫ β = α ≫ u') (sqV : v ≫ γ = β ≫ v')
    (hex : Ex u' v') : Ex u v := by
  have sqL (x : K) : β.hom (u.hom x) = u'.hom (α.hom x) :=
    congrArg (fun ψ => ψ.hom x) sqU
  have sqR (y : L) : γ.hom (v.hom y) = v'.hom (β.hom y) :=
    congrArg (fun ψ => ψ.hom y) sqV
  have retL (y : L) : (inv β).hom (β.hom y) = y :=
    congrArg (fun ψ => ψ.hom y) (IsIso.hom_inv_id β)
  have retM (z : M) : (inv γ).hom (γ.hom z) = z :=
    congrArg (fun ψ => ψ.hom z) (IsIso.hom_inv_id γ)
  have secK (x' : K') : α.hom ((inv α).hom x') = x' :=
    congrArg (fun ψ => ψ.hom x') (IsIso.inv_hom_id α)
  have injL : Function.Injective β.hom := fun y₁ y₂ hy => by
    rw [← retL y₁, hy, retL]
  have injM : Function.Injective γ.hom := fun z₁ z₂ hz => by
    rw [← retM z₁, hz, retM]
  intro y
  constructor
  · intro hy
    obtain ⟨x', hx'⟩ := (hex (β.hom y)).1 (by rw [← sqR, hy, map_zero])
    have key : β.hom (u.hom ((inv α).hom x')) = β.hom y := by rw [sqL, secK, hx']
    exact ⟨(inv α).hom x', injL key⟩
  · rintro ⟨x, rfl⟩
    have key : γ.hom (v.hom (u.hom x)) = 0 := by
      rw [sqR, sqL, (hex _).2 ⟨_, rfl⟩]
    exact injM (key.trans (map_zero γ.hom).symm)

theorem ex_neg_left {K L M : Vect3} {u : K ⟶ L} {v : L ⟶ M} :
    Ex (-u) v ↔ Ex u v := by
  have hr : Set.range (-u).hom = Set.range u.hom := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨-x, by rw [map_neg]; rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨-x, by show -(u.hom (-x)) = _; rw [map_neg, neg_neg]⟩
  exact forall_congr' fun y => by rw [hr]

theorem ex_neg_right {K L M : Vect3} {u : K ⟶ L} {v : L ⟶ M} :
    Ex u (-v) ↔ Ex u v :=
  forall_congr' fun y => by
    have hn : (-v).hom y = -(v.hom y) := rfl
    rw [hn, neg_eq_zero]

def IsExactTriangle (D : Triangle K1Mod) : Prop :=
  ∀ s, Ex (D.mor₁ s) (D.mor₂ s) ∧ Ex (D.mor₂ s) (D.mor₃ s) ∧
    Ex (D.mor₃ s) ((D.mor₁⟦(1 : ℤ)⟧') s)

def coneObj {X Y : K1Mod} (f : X ⟶ Y) : K1Mod := fun i =>
  ModuleCat.of (ZMod 3)
    ((Y i ⧸ LinearMap.range (f i).hom) × LinearMap.ker ((f⟦(1 : ℤ)⟧') i).hom)

def coneMor₂ {X Y : K1Mod} (f : X ⟶ Y) : Y ⟶ coneObj f := fun i =>
  ModuleCat.ofHom (LinearMap.prod (LinearMap.range (f i).hom).mkQ 0)

def coneMor₃ {X Y : K1Mod} (f : X ⟶ Y) : coneObj f ⟶ X⟦(1 : ℤ)⟧ := fun i =>
  ModuleCat.ofHom
    ((LinearMap.ker ((f⟦(1 : ℤ)⟧') i).hom).subtype ∘ₗ LinearMap.snd _ _ _)

theorem cone_isExact {V W : K1Mod} (φ : V ⟶ W) :
    IsExactTriangle (Triangle.mk φ (coneMor₂ φ) (coneMor₃ φ)) := by
  intro t
  have atW : Ex (φ t) (coneMor₂ φ t) := by
    intro w
    have hmk : Submodule.mkQ (LinearMap.range (φ t).hom) w = 0 ↔
        w ∈ LinearMap.range (φ t).hom := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hw
      have hfst : Submodule.mkQ (LinearMap.range (φ t).hom) w = 0 := congrArg Prod.fst hw
      exact hmk.1 hfst
    · intro hw
      exact Prod.ext (hmk.2 hw) rfl
  have atCone : Ex (coneMor₂ φ t) (coneMor₃ φ t) := by
    intro p
    change ((p.2 : (V⟦(1 : ℤ)⟧) t) = 0 ↔ _)
    constructor
    · intro hp
      obtain ⟨w, hw⟩ := Submodule.mkQ_surjective _ p.1
      exact ⟨w, Prod.ext hw (Subtype.ext hp.symm)⟩
    · rintro ⟨w, rfl⟩
      rfl
  have atShift : Ex (coneMor₃ φ t) ((φ⟦(1 : ℤ)⟧') t) := by
    intro x
    constructor
    · intro hx
      exact ⟨(0, ⟨x, hx⟩), rfl⟩
    · rintro ⟨p, rfl⟩
      exact p.2.2
  exact ⟨atW, atCone, atShift⟩

theorem fill {A B C A₁ B₁ A' B' C' A₁' B₁' : Vect3}
    {i : A ⟶ B} {j : B ⟶ C} {k : C ⟶ A₁} {i₁ : A₁ ⟶ B₁}
    {i' : A' ⟶ B'} {j' : B' ⟶ C'} {k' : C' ⟶ A₁'} {i₁' : A₁' ⟶ B₁'}
    (α : A ⟶ A') (β : B ⟶ B') (α₁ : A₁ ⟶ A₁') (β₁ : B₁ ⟶ B₁')
    (exB : Ex i j) (exC : Ex j k) (exA : Ex k i₁)
    (exB' : Ex i' j') (exC' : Ex j' k') (exA' : Ex k' i₁')
    (comm : i ≫ β = α ≫ i') (comm₁ : i₁ ≫ β₁ = α₁ ≫ i₁') :
    ∃ γ : C ⟶ C', j ≫ γ = β ≫ j' ∧ k ≫ α₁ = γ ≫ k' := by
  have sq (x : A) : β.hom (i.hom x) = i'.hom (α.hom x) :=
    congrArg (fun ψ => ψ.hom x) comm
  have sq₁ (x : A₁) : β₁.hom (i₁.hom x) = i₁'.hom (α₁.hom x) :=
    congrArg (fun ψ => ψ.hom x) comm₁
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl (LinearMap.range j.hom)
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective k'.hom.rangeRestrict
    (LinearMap.range_rangeRestrict _)
  obtain ⟨τ, hτ⟩ := LinearMap.exists_rightInverse_of_surjective j.hom.rangeRestrict
    (LinearMap.range_rangeRestrict _)
  have kill (y : B) (hy : j.hom y = 0) : j'.hom (β.hom y) = 0 := by
    obtain ⟨x, rfl⟩ := (exB y).1 hy
    rw [sq]
    exact (exB' _).2 ⟨_, rfl⟩
  -- On the range of `j`, lift along a section and push forward.
  let p : LinearMap.range j.hom →ₗ[ZMod 3] C' := j'.hom ∘ₗ β.hom ∘ₗ τ
  have hp (y : B) : p ⟨j.hom y, ⟨y, rfl⟩⟩ = j'.hom (β.hom y) := by
    have hsec : j.hom (τ ⟨j.hom y, ⟨y, rfl⟩⟩) = j.hom y :=
      congrArg Subtype.val (LinearMap.congr_fun hτ ⟨j.hom y, ⟨y, rfl⟩⟩)
    have hdiff := kill (τ ⟨j.hom y, ⟨y, rfl⟩⟩ - y) (by rw [map_sub, hsec, sub_self])
    rw [map_sub, map_sub] at hdiff
    exact sub_eq_zero.1 hdiff
  have inRange (v : V) : α₁.hom (k.hom v) ∈ LinearMap.range k'.hom := by
    refine (exA' _).1 ?_
    rw [← sq₁, (exA _).2 ⟨_, rfl⟩, map_zero]
  let q : V →ₗ[ZMod 3] C' := σ ∘ₗ (α₁.hom ∘ₗ k.hom ∘ₗ V.subtype).codRestrict _ inRange
  have hq (v : V) : k'.hom (q v) = α₁.hom (k.hom v) :=
    congrArg Subtype.val (LinearMap.congr_fun hσ ⟨α₁.hom (k.hom v), inRange v⟩)
  let r := LinearMap.ofIsCompl hV p q
  have viaR : LinearMap.ofIsCompl hV (k'.hom ∘ₗ p) (k'.hom ∘ₗ q) = k'.hom ∘ₗ r :=
    LinearMap.ofIsCompl_eq hV (fun u => by simp [r, LinearMap.ofIsCompl_apply_left])
      (fun u => by simp [r, LinearMap.ofIsCompl_apply_right])
  have viaK : LinearMap.ofIsCompl hV (k'.hom ∘ₗ p) (k'.hom ∘ₗ q) = α₁.hom ∘ₗ k.hom := by
    refine LinearMap.ofIsCompl_eq hV (fun u => ?_) (fun v => ?_)
    · obtain ⟨_, ⟨y, rfl⟩⟩ := u
      rw [LinearMap.comp_apply, hp, LinearMap.comp_apply, (exC' _).2 ⟨_, rfl⟩,
        (exC _).2 ⟨_, rfl⟩, map_zero]
    · rw [LinearMap.comp_apply, hq, LinearMap.comp_apply]
  refine ⟨ModuleCat.ofHom r, ModuleCat.hom_ext (LinearMap.ext fun y => ?_),
    ModuleCat.hom_ext (viaK.symm.trans viaR)⟩
  show r (j.hom y) = j'.hom (β.hom y)
  rw [← hp y]
  exact LinearMap.ofIsCompl_apply_left hV ⟨j.hom y, ⟨y, rfl⟩⟩

theorem eq_zero_of_isZero {A : K1Mod} (hA : IsZero A) (t : ZMod 4) (z : A t) : z = 0 := by
  have hid : 𝟙 A = 0 := hA.eq_of_src _ _
  exact congrArg (fun ψ => (ψ t).hom z) hid

theorem isExact_of_iso {S D : Triangle K1Mod} (θ : D ≅ S)
    (hS : IsExactTriangle S) : IsExactTriangle D := by
  intro t
  have i₁ : IsIso (θ.hom.hom₁ t) := inferInstanceAs (IsIso ((Triangle.π₁.mapIso θ).hom t))
  have i₂ : IsIso (θ.hom.hom₂ t) := inferInstanceAs (IsIso ((Triangle.π₂.mapIso θ).hom t))
  have i₃ : IsIso (θ.hom.hom₃ t) := inferInstanceAs (IsIso ((Triangle.π₃.mapIso θ).hom t))
  have i₄ : IsIso ((θ.hom.hom₁⟦(1 : ℤ)⟧') t) :=
    inferInstanceAs (IsIso
      (((shiftFunctor K1Mod (1 : ℤ)).mapIso <| Triangle.π₁.mapIso θ).hom t))
  have i₅ : IsIso ((θ.hom.hom₂⟦(1 : ℤ)⟧') t) :=
    inferInstanceAs (IsIso
      (((shiftFunctor K1Mod (1 : ℤ)).mapIso <| Triangle.π₂.mapIso θ).hom t))
  have sq₄ : D.mor₁⟦(1 : ℤ)⟧' ≫ θ.hom.hom₂⟦(1 : ℤ)⟧' =
      θ.hom.hom₁⟦(1 : ℤ)⟧' ≫ S.mor₁⟦(1 : ℤ)⟧' := by
    refine ((shiftFunctor K1Mod (1 : ℤ)).map_comp _ _).symm.trans ?_
    rw [θ.hom.comm₁, CategoryTheory.Functor.map_comp]
  refine ⟨?_, ?_, ?_⟩
  · exact ex_of_iso (θ.hom.hom₁ t) (θ.hom.hom₂ t) (θ.hom.hom₃ t)
      (congrArg (fun ψ => ψ t) θ.hom.comm₁) (congrArg (fun ψ => ψ t) θ.hom.comm₂) (hS t).1
  · exact ex_of_iso (θ.hom.hom₂ t) (θ.hom.hom₃ t) ((θ.hom.hom₁⟦(1 : ℤ)⟧') t)
      (congrArg (fun ψ => ψ t) θ.hom.comm₂) (congrArg (fun ψ => ψ t) θ.hom.comm₃) (hS t).2.1
  · exact ex_of_iso (θ.hom.hom₃ t) ((θ.hom.hom₁⟦(1 : ℤ)⟧') t) ((θ.hom.hom₂⟦(1 : ℤ)⟧') t)
      (congrArg (fun ψ => ψ t) θ.hom.comm₃) (congrArg (fun ψ => ψ t) sq₄) (hS t).2.2

theorem contractible_isExact (X : K1Mod) : IsExactTriangle (contractibleTriangle X) := by
  intro t
  have triv := eq_zero_of_isZero (isZero_zero K1Mod) t
  have shiftId (u : (X⟦(1 : ℤ)⟧) t) :
      (((shiftFunctor K1Mod (1 : ℤ)).map (𝟙 X)) t).hom u = u := by
    rw [CategoryTheory.Functor.map_id]
    rfl
  refine ⟨fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => triv _⟩,
    fun z => ⟨fun _ => ⟨0, (triv _).trans (triv _).symm⟩, fun _ => rfl⟩,
    fun x => ⟨fun hx => ⟨0, ?_⟩, fun ⟨y, hy⟩ => ?_⟩⟩
  · rw [map_zero]
    exact ((shiftId x).symm.trans hx).symm
  · have hx : x = 0 := by rw [← hy, triv y]; exact map_zero _
    exact (shiftId x).trans hx

theorem isExact_rotate_iff (S : Triangle K1Mod) :
    IsExactTriangle S ↔ IsExactTriangle S.rotate := by
  constructor
  · intro hS t
    have second : Ex (S.mor₃ t) (-((S.mor₁⟦(1 : ℤ)⟧') t)) :=
      ex_neg_right.2 (hS t).2.2
    have third : Ex (-((S.mor₁⟦(1 : ℤ)⟧') t)) ((S.mor₂⟦(1 : ℤ)⟧') t) :=
      ex_neg_left.2 (hS (t + (1 : ℤ) • (1 : ZMod 4))).1
    exact ⟨(hS t).2.1, second, third⟩
  · intro hR t
    have mid (r : ZMod 4) : Ex (S.mor₃ r) (-((S.mor₁⟦(1 : ℤ)⟧') r)) :=
      (hR r).2.1
    have back (r : ZMod 4) : Ex (-((S.mor₁⟦(1 : ℤ)⟧') r)) ((S.mor₂⟦(1 : ℤ)⟧') r) :=
      (hR r).2.2
    have first : Ex (S.mor₁ t) (S.mor₂ t) := by
      obtain ⟨s, rfl⟩ : ∃ s : ZMod 4, s + (1 : ℤ) • (1 : ZMod 4) = t :=
        ⟨t - (1 : ℤ) • (1 : ZMod 4), sub_add_cancel _ _⟩
      exact ex_neg_left.1 (back s)
    exact ⟨first, (hR t).1, ex_neg_right.1 (mid t)⟩

instance :
    Pretriangulated K1Mod where
  distinguishedTriangles := {D | IsExactTriangle D}
  isomorphic_distinguished _ hD _ θ := isExact_of_iso θ hD
  contractible_distinguished V := contractible_isExact V
  distinguished_cocone_triangle φ :=
    ⟨coneObj φ, coneMor₂ φ, coneMor₃ φ, cone_isExact φ⟩
  rotate_distinguished_triangle S := isExact_rotate_iff S
  complete_distinguished_triangle_morphism S D hS hD α β comm := by
    have exS : IsExactTriangle S := hS
    have exD : IsExactTriangle D := hD
    have commShift :
        S.mor₁⟦(1 : ℤ)⟧' ≫ β⟦(1 : ℤ)⟧' = α⟦(1 : ℤ)⟧' ≫ D.mor₁⟦(1 : ℤ)⟧' := by
      refine ((shiftFunctor K1Mod (1 : ℤ)).map_comp _ _).symm.trans ?_
      rw [comm, CategoryTheory.Functor.map_comp]
    have degreewise (t : ZMod 4) : ∃ γ : S.obj₃ t ⟶ D.obj₃ t,
        S.mor₂ t ≫ γ = β t ≫ D.mor₂ t ∧
          S.mor₃ t ≫ (α⟦(1 : ℤ)⟧') t = γ ≫ D.mor₃ t :=
      fill (α t) (β t) ((α⟦(1 : ℤ)⟧') t) ((β⟦(1 : ℤ)⟧') t)
        (exS t).1 (exS t).2.1 (exS t).2.2 (exD t).1 (exD t).2.1 (exD t).2.2
        (congrArg (fun ψ => ψ t) comm) (congrArg (fun ψ => ψ t) commShift)
    choose w hw using degreewise
    exact ⟨w, GradedObject.hom_ext _ _ fun t => (hw t).1,
      GradedObject.hom_ext _ _ fun t => (hw t).2⟩

theorem ofSequence_isIso {𝒟 : Type*} [Category* 𝒟] {W : ℕ → 𝒟}
    (s : ∀ m, W m ⟶ W (m + 1)) [hs : ∀ m, IsIso (s m)] :
    ∀ n : ℕ, IsIso ((Functor.ofSequence s).map (homOfLE (Nat.zero_le n))) := by
  intro n
  induction n with
  | zero =>
    have hid : homOfLE (Nat.zero_le 0) = 𝟙 (0 : ℕ) := rfl
    rw [hid, (Functor.ofSequence s).map_id]
    infer_instance
  | succ m ih =>
    have hcut : homOfLE (Nat.zero_le (m + 1)) =
        homOfLE (Nat.zero_le m) ≫ homOfLE (Nat.le_add_right m 1) := rfl
    rw [hcut, (Functor.ofSequence s).map_comp, Functor.ofSequence_map_homOfLE_succ]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ ih (hs m)

theorem isZero_of_isIso_eq_zero {V W : K1Mod} (ψ : V ⟶ W)
    (hψ : IsIso ψ) (hzero : ψ = 0) : IsZero V := by
  subst hzero
  rw [IsZero.iff_id_eq_zero]
  exact (IsIso.hom_inv_id (0 : V ⟶ W)).symm.trans zero_comp

def unitOne : (𝟙_ K1Mod) 0 :=
  (GradedObject.Monoidal.tensorUnit₀
    (I := ZMod 4) (C := Vect3)).inv.hom (1 : ZMod 3)

theorem unitOne_ne_zero : unitOne ≠ 0 := by
  intro h
  have toOne : (GradedObject.Monoidal.tensorUnit₀ (I := ZMod 4) (C := Vect3)).hom.hom unitOne =
      (1 : ZMod 3) :=
    congrArg (fun ψ => ψ.hom (1 : ZMod 3))
      (GradedObject.Monoidal.tensorUnit₀
        (I := ZMod 4) (C := Vect3)).inv_hom_id
  have toZero :=
    congrArg (GradedObject.Monoidal.tensorUnit₀ (I := ZMod 4) (C := Vect3)).hom.hom h
  rw [map_zero] at toZero
  exact (by decide : (1 : ZMod 3) ≠ 0) (toOne.symm.trans toZero)

theorem three_smul_unit_apply (s : ZMod 4) (x : (𝟙_ K1Mod) s) :
    ((((3 : ℕ) : ℤ) ^ 1 • 𝟙 (𝟙_ K1Mod)) s).hom x = 0 := by
  have char3 : (((((3 : ℕ) : ℤ) ^ 1 : ℤ)) : ZMod 3) = 0 := by decide
  change (((3 : ℕ) : ℤ) ^ 1 • x) = 0
  rw [← Int.cast_smul_eq_zsmul (ZMod 3), char3, zero_smul]

def moore3 :
    MooreSpectrum K1Mod 3 1 where
  obj := coneObj
    ((((3 : ℕ) : ℤ) ^ 1) • 𝟙 (𝟙_ K1Mod))
  incl := coneMor₂ _
  bdry := coneMor₃ _
  distinguished := cone_isExact _

theorem moore3_not_isZero : ¬ IsZero moore3.obj := by
  intro hM
  have hpair := eq_zero_of_isZero hM 0
    ((Submodule.mkQ _ unitOne, 0) :
      (coneObj ((((3 : ℕ) : ℤ) ^ 1) • 𝟙 (𝟙_ K1Mod))) 0)
  have hclass : Submodule.mkQ _ unitOne = 0 := congrArg Prod.fst hpair
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hclass
  obtain ⟨u, hu⟩ := hclass
  exact unitOne_ne_zero (hu.symm.trans (three_smul_unit_apply 0 u))

theorem four_smul_one : (2 * ((3 : ℕ) : ℤ) - 2) • (1 : ZMod 4) = 0 := by
  decide

def periodicity (V : K1Mod) :
    V⟦2 * ((3 : ℕ) : ℤ) - 2⟧ ≅ V :=
  GradedObject.isoMk _ _ fun s => eqToIso (by
    change V (s + (2 * ((3 : ℕ) : ℤ) - 2) • (1 : ZMod 4)) = V s
    rw [four_smul_one, add_zero])

def v1 : moore3.obj⟦2 * ((3 : ℕ) : ℤ) - 2⟧ ⟶ moore3.obj :=
  (periodicity moore3.obj).hom

theorem shift_not_isZero {A : K1Mod} (hA : ¬ IsZero A) (k : ℤ) : ¬ IsZero (A⟦k⟧) := by
  intro hk
  have hback := (shiftFunctor K1Mod (-k)).map_isZero hk
  let σ := shiftFunctorCompIsoId K1Mod k (-k) (add_neg_cancel k)
  exact hA (hback.of_iso (σ.app A).symm)

def v1Telescope :
    MooreSpectrum.V1Telescope moore3 ⟨1, rfl⟩ v1 where
  toSelfMapTelescope :=
    telescopeOf v1
  iterate_ne_zero n h := by
    have stepIso : ∀ m, IsIso (selfMapTelescopeMap v1 m) := by
      intro m
      unfold selfMapTelescopeMap v1
      infer_instance
    have compIso := ofSequence_isIso (selfMapTelescopeMap v1) n
    exact shift_not_isZero moore3_not_isZero
      (-(((0 : ℕ) : ℤ) * (2 * ((3 : ℕ) : ℤ) - 2)))
      (isZero_of_isIso_eq_zero _ compIso h)

section Generic

variable {C : Type*} [Category* C]
variable [Preadditive C] [HasShift C ℤ] [∀ k : ℤ, (shiftFunctor C k).Additive]

theorem iterate_ne_zero_of_iso_comp_idem
    {Z : C} {r : ℤ} (φ : Z⟦r⟧ ≅ Z) (p : Z ⟶ Z) (hp : p ≫ p = p)
    (hφ : p⟦r⟧' ≫ φ.hom = φ.hom ≫ p) (hne : p ≠ 0) (m : ℕ) :
    (Functor.ofSequence (selfMapTelescopeMap (φ.hom ≫ p))).map
      (homOfLE (Nat.zero_le m)) ≠ 0 := by
  let P (k : ℕ) : Z⟦-((k : ℤ) * r)⟧ ⟶ Z⟦-((k : ℤ) * r)⟧ := p⟦-((k : ℤ) * r)⟧'
  let T (k : ℕ) : Z⟦-(((0 : ℕ) : ℤ) * r)⟧ ⟶ Z⟦-((k : ℤ) * r)⟧ :=
    (Functor.ofSequence (selfMapTelescopeMap (φ.hom ≫ p))).map (homOfLE k.zero_le)
  have idemP (k : ℕ) : P k ≫ P k = P k := by
    simp only [P]
    rw [← Functor.map_comp, hp]
  have T_zero : T 0 = 𝟙 _ := by
    have idLe : homOfLE (Nat.zero_le 0) = 𝟙 (0 : ℕ) := rfl
    simp only [T]
    rw [idLe, CategoryTheory.Functor.map_id]
    rfl
  have T_succ (k : ℕ) : T (k + 1) = T k ≫ selfMapTelescopeMap (φ.hom ≫ p) k := by
    have cut : homOfLE (Nat.zero_le (k + 1)) =
        homOfLE (Nat.zero_le k) ≫ homOfLE (Nat.le_add_right k 1) := rfl
    simp only [T]
    rw [cut, CategoryTheory.Functor.map_comp, Functor.ofSequence_map_homOfLE_succ]
    rfl
  -- A transition map factors as an isomorphism and then the shifted idempotent;
  -- the isomorphism commutes with the shifted idempotents.
  have factor (k : ℕ) : ∃ s : Z⟦-((k : ℤ) * r)⟧ ⟶ Z⟦-(((k + 1 : ℕ) : ℤ) * r)⟧,
      IsIso s ∧ selfMapTelescopeMap (φ.hom ≫ p) k = s ≫ P (k + 1) ∧
        P k ≫ s = s ≫ P (k + 1) := by
    have hsum : r + -(((k + 1 : ℕ) : ℤ) * r) = -((k : ℤ) * r) := by
      rw [Nat.cast_succ, add_one_mul, neg_add, add_left_comm, add_neg_cancel, add_zero]
    let a := (shiftFunctorAdd' C r (-(((k + 1 : ℕ) : ℤ) * r)) (-((k : ℤ) * r)) hsum).hom.app Z
    let s := a ≫ φ.hom⟦-(((k + 1 : ℕ) : ℤ) * r)⟧'
    refine ⟨s, inferInstance, ?_, ?_⟩
    · simp only [selfMapTelescopeMap, s, P, Functor.map_comp, Category.assoc]
      rfl
    · have square :=
        (shiftFunctorAdd' C r (-(((k + 1 : ℕ) : ℤ) * r)) (-((k : ℤ) * r)) hsum).hom.naturality p
      simp only [Functor.comp_map] at square
      simp only [s, P, ← Category.assoc]
      rw [square, Category.assoc, ← Functor.map_comp, hφ, Functor.map_comp, Category.assoc]
  -- Followed by the idempotent, the composite cannot be told from an isomorphism.
  have agree (k : ℕ) : ∃ S : Z⟦-(((0 : ℕ) : ℤ) * r)⟧ ⟶ Z⟦-((k : ℤ) * r)⟧,
      IsIso S ∧ T k ≫ P k = S ≫ P k := by
    induction k with
    | zero =>
      refine ⟨𝟙 _, inferInstance, ?_⟩
      rw [T_zero]
    | succ k ih =>
      obtain ⟨S, hS, hTS⟩ := ih
      obtain ⟨s, hs, hfac, hcomm⟩ := factor k
      refine ⟨S ≫ s, inferInstance, ?_⟩
      calc T (k + 1) ≫ P (k + 1)
          _ = (T k ≫ s ≫ P (k + 1)) ≫ P (k + 1) := by rw [T_succ, hfac]
          _ = T k ≫ s ≫ P (k + 1) := by rw [Category.assoc, Category.assoc, idemP]
          _ = (T k ≫ P k) ≫ s := by rw [← hcomm, Category.assoc]
          _ = (S ≫ s) ≫ P (k + 1) := by rw [hTS, Category.assoc, hcomm, Category.assoc]
  intro vanish
  obtain ⟨S, hS, hTS⟩ := agree m
  have hSP : S ≫ P m = 0 := by
    rw [← hTS, show T m = 0 from vanish]
    exact zero_comp
  have hPm : P m = 0 := by rw [← cancel_epi S, hSP, comp_zero]
  refine hne ((shiftFunctor C (-((m : ℤ) * r))).map_injective ?_)
  exact hPm.trans (Functor.map_zero _ _ _).symm

end Generic

theorem periodicity_hom_naturality
    {V W : K1Mod} (f : V ⟶ W) :
    f⟦2 * ((3 : ℕ) : ℤ) - 2⟧' ≫ (periodicity W).hom =
      (periodicity V).hom ≫ f := by
  have move : ∀ (s t : ZMod 4) (hst : s = t),
      f s ≫ eqToHom (congrArg W hst) = eqToHom (congrArg V hst) ≫ f t := by
    intro s t hst
    subst hst
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  refine GradedObject.hom_ext _ _ fun s => ?_
  exact move _ _ (by rw [four_smul_one]; exact add_zero s)

def bottomCell :
    moore3.obj ⟶ moore3.obj :=
  fun _ => ModuleCat.ofHom
    (LinearMap.inl (ZMod 3) _ _ ∘ₗ
      LinearMap.fst (ZMod 3) _ _)

theorem bottomCell_idem : bottomCell ≫ bottomCell = bottomCell := by
  refine GradedObject.hom_ext _ _ fun _ => ?_
  exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

theorem bottomCell_ne_zero : bottomCell ≠ 0 := by
  intro hcell
  have onUnit := congrArg (fun ψ : moore3.obj ⟶ moore3.obj => (ψ 0).hom
    ((Submodule.mkQ _ unitOne, 0) :
      (coneObj ((((3 : ℕ) : ℤ) ^ 1) • 𝟙 (𝟙_ K1Mod))) 0)) hcell
  have hclass : Submodule.mkQ _ unitOne = 0 := congrArg Prod.fst onUnit
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hclass
  obtain ⟨u, hu⟩ := hclass
  exact unitOne_ne_zero (hu.symm.trans (three_smul_unit_apply 0 u))

theorem bottomCell_ne_id : bottomCell ≠ 𝟙 moore3.obj := by
  intro hcell
  have wrap : (0 : ZMod 4) = 3 + (1 : ℤ) • (1 : ZMod 4) := by decide
  -- Carry the unit class to the degree where the top cell sees it.
  let y : (𝟙_ K1Mod) (3 + (1 : ℤ) • (1 : ZMod 4)) :=
    (eqToHom (congrArg (𝟙_ K1Mod) wrap)).hom unitOne
  have hy : y ∈ LinearMap.ker (((((((3 : ℕ) : ℤ) ^ 1) • 𝟙 (𝟙_ K1Mod))⟦(1 : ℤ)⟧') 3).hom) :=
    three_smul_unit_apply _ y
  have onTop := congrArg (fun ψ : moore3.obj ⟶ moore3.obj => ((ψ 3).hom
    ((0, ⟨y, hy⟩) : (coneObj ((((3 : ℕ) : ℤ) ^ 1) • 𝟙 (𝟙_ K1Mod))) 3)).2.1) hcell
  change 0 = y at onTop
  have return_y : (eqToHom (congrArg (𝟙_ K1Mod) wrap.symm)).hom y = unitOne := by
    change (eqToHom (congrArg (𝟙_ K1Mod) wrap) ≫
      eqToHom (congrArg (𝟙_ K1Mod) wrap.symm)).hom unitOne = unitOne
    rw [eqToHom_trans, eqToHom_refl]
    rfl
  have return_zero := congrArg (eqToHom (congrArg (𝟙_ K1Mod) wrap.symm)).hom onTop
  rw [map_zero] at return_zero
  exact unitOne_ne_zero (return_y.symm.trans return_zero.symm)

def v1Bottom :
    moore3.obj⟦2 * ((3 : ℕ) : ℤ) - 2⟧ ⟶
      moore3.obj :=
  Iso.hom (periodicity moore3.obj) ≫ bottomCell

theorem v1Bottom_not_isIso : ¬ IsIso v1Bottom := by
  intro hv
  have whole : IsIso ((periodicity moore3.obj).hom ≫ bottomCell) := hv
  have cell : IsIso bottomCell :=
    IsIso.of_isIso_comp_left (periodicity moore3.obj).hom bottomCell
  -- Cancelling an invertible idempotent from its square leaves the identity.
  exact bottomCell_ne_id
    ((cancel_epi bottomCell).1 (bottomCell_idem.trans (Category.comp_id bottomCell).symm))

def v1TelescopeBottom :
    MooreSpectrum.V1Telescope moore3 ⟨1, rfl⟩ v1Bottom where
  toSelfMapTelescope :=
    telescopeOf v1Bottom
  iterate_ne_zero :=
    iterate_ne_zero_of_iso_comp_idem
      (periodicity moore3.obj) bottomCell bottomCell_idem
      (periodicity_hom_naturality bottomCell)
      bottomCell_ne_zero

end HT.Witnesses.AlgebraicTopology.Spectrum.Moore

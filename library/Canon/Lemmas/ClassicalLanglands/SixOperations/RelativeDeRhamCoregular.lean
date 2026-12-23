import Canon.Lemmas.Algebra.Homology.AcyclicAmplitude
import Canon.Lemmas.ClassicalLanglands.SixOperations.KashiwaraUnitStalk
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# The class adapted to the homomorphisms out of a presented bimodule

Let a bimodule `T` over `X` be presented near every point by `d` commuting sections that are
regular on the right. The sheaves on whose germs every such family acts surjectively level by level
form a class adapted to `Hom(T, -)`, and every `d`-th cosyzygy by sheaves of the class is in it:
each step of a coresolution gains one level. So the derived homomorphisms out of `T` have
amplitude `≤ d`.

## Main results

* `SheafRightQuotient.isAcyclicClass_homCoregular`.
* `SheafRightQuotient.cosyzygiesIn_homCoregular`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace CategoryTheory.Functor.IsAcyclicClass

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] {F : C ⥤ D}
  {P : ObjectProperty C}

/-- A class adapted to a functor is closed under finite products. -/
theorem isClosedUnderFiniteProducts (hP : F.IsAcyclicClass P) :
    P.IsClosedUnderFiniteProducts :=
  have : P.IsClosedUnderIsomorphisms := ⟨hP.of_iso⟩
  have : P.IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) := ⟨fun _ ⟨p⟩ ↦
    hP.of_isZero ((IsZero.iff_id_eq_zero _).2 (p.isLimit.hom_ext fun j ↦ j.as.elim))⟩
  have : P.IsClosedUnderBinaryProducts := ⟨fun _ ⟨p⟩ ↦
    hP.of_iso (biprod.isoProd _ _ ≪≫ (HasLimit.isoOfNatIso (diagramIsoPair p.diag)).symm ≪≫
      (limit.isLimit p.diag).conePointUniqueUpToIso p.isLimit)
      (hP.biprod (p.prop_diag_obj ⟨WalkingPair.left⟩) (p.prop_diag_obj ⟨WalkingPair.right⟩))⟩
  .mk'

end CategoryTheory.Functor.IsAcyclicClass

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

open RightQuotient

variable {X : TopCat.{u}} {R R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

section Stalk

variable {U : Opens X} {d : ℕ} {a : Fin d → R.obj.obj (op U)} {x : X} (hx : x ∈ U)

variable (a) in
/-- The sections act surjectively below level `k`. -/
def IsStalkCoregularBelow (k : ℕ) (M : SheafOfModules.{u} R) : Prop :=
  ∀ i : Fin d, i.1 < k → ∀ t ∈ killedStalk R a hx M i,
    ∃ t' ∈ killedStalk R a hx M i, stalkSMul R a hx M i t' = t

variable (hc : ∀ i i', Commute (a i) (a i')) {S : ShortComplex (SheafOfModules.{u} R)}
  (hS : S.ShortExact) {k : ℕ}

include hc hS in
/-- Below the levels at which the sections act surjectively on the first term the killed germs of
the second map onto those of the third. -/
theorem exists_killedStalk_map_eq (h₁ : IsStalkCoregularBelow a hx k S.X₁) :
    ∀ j ≤ k, j ≤ d → ∀ z ∈ killedStalk R a hx S.X₃ j,
      ∃ y ∈ killedStalk R a hx S.X₂ j, (SheafOfModules.stalkAb R x).map S.g y = z
  | 0, _, _, z, _ => by
    obtain ⟨y, hy⟩ := ((SheafOfModules.shortExact_iff_stalkAb S).1 hS x).ab_surjective_g z
    exact ⟨y, (killedStalk_zero R a hx S.X₂).ge (AddSubgroup.mem_top y), hy⟩
  | j + 1, hjk, hjd, z, hz => by
    have hSx := (SheafOfModules.shortExact_iff_stalkAb S).1 hS x
    let i : Fin d := ⟨j, hjd⟩
    obtain ⟨y, hy, rfl⟩ := exists_killedStalk_map_eq h₁ j (Nat.le_of_succ_le hjk)
      (Nat.le_of_succ_le hjd) z (killedStalk_succ_le R a hx S.X₃ j hz)
    obtain ⟨w, hw⟩ := (ShortComplex.ab_exact_iff _).1 hSx.exact (stalkSMul R a hx S.X₂ i y)
      ((stalkMap_stalkSMul R a hx S.X₂ S.g i y).trans
        ((mem_killedStalk R a hx S.X₃).1 hz i j.lt_succ_self))
    have hwk : w ∈ killedStalk R a hx S.X₁ i := (mem_killedStalk R a hx S.X₁).2 fun l hl ↦
      hSx.ab_injective_f (((stalkMap_stalkSMul R a hx S.X₁ S.f l w).trans
        (((congrArg (stalkSMul R a hx S.X₂ l) hw).trans (stalkSMul_comm R a hc hx S.X₂ l i y)).trans
          ((congrArg (stalkSMul R a hx S.X₂ i) ((mem_killedStalk R a hx S.X₂).1 hy l hl)).trans
            (map_zero _)))).trans (map_zero _).symm)
    obtain ⟨w', hw', hww'⟩ := h₁ i hjk w hwk
    refine ⟨y - (SheafOfModules.stalkAb R x).map S.f w',
      (mem_killedStalk R a hx S.X₂).2 fun l hl ↦ ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | h
      · rw [map_sub, (mem_killedStalk R a hx S.X₂).1 hy l h, ← stalkMap_stalkSMul,
          (mem_killedStalk R a hx S.X₁).1 hw' l h, map_zero, sub_zero]
      · rw [show l = i from Fin.ext h, map_sub, ← stalkMap_stalkSMul, hww', sub_eq_zero]
        exact hw.symm
    · rw [map_sub, show (SheafOfModules.stalkAb R x).map S.g
        ((SheafOfModules.stalkAb R x).map S.f w') = 0 from
          ConcreteCategory.congr_hom (S.map (SheafOfModules.stalkAb R x)).zero w', sub_zero]

include hc hS in
/-- A quotient gains one level. -/
theorem isStalkCoregularBelow_X₃ (h₁ : IsStalkCoregularBelow a hx k S.X₁)
    (h₂ : IsStalkCoregularBelow a hx (k + 1) S.X₂) :
    IsStalkCoregularBelow a hx (k + 1) S.X₃ := fun i hi z hz ↦ by
  obtain ⟨y, hy, rfl⟩ :=
    exists_killedStalk_map_eq hx hc hS h₁ i (Nat.lt_succ_iff.1 hi) i.2.le z hz
  obtain ⟨y', hy', rfl⟩ := h₂ i hi y hy
  exact ⟨_, stalkMap_mem_killedStalk R a hx i S.g hy',
    (stalkMap_stalkSMul R a hx S.X₂ S.g i y').symm⟩

include hc hS in
/-- An extension keeps the level. -/
theorem isStalkCoregularBelow_X₂ (h₁ : IsStalkCoregularBelow a hx k S.X₁)
    (h₃ : IsStalkCoregularBelow a hx k S.X₃) :
    IsStalkCoregularBelow a hx k S.X₂ := fun i hi y hy ↦ by
  have hSx := (SheafOfModules.shortExact_iff_stalkAb S).1 hS x
  obtain ⟨z, hz, hzy⟩ := h₃ i hi _ (stalkMap_mem_killedStalk R a hx i S.g hy)
  obtain ⟨y', hy', rfl⟩ := exists_killedStalk_map_eq hx hc hS h₁ i hi.le i.2.le z hz
  obtain ⟨w, hw⟩ := (ShortComplex.ab_exact_iff _).1 hSx.exact (y - stalkSMul R a hx S.X₂ i y')
    ((map_sub _ _ _).trans (sub_eq_zero.2
      (hzy.symm.trans (stalkMap_stalkSMul R a hx S.X₂ S.g i y').symm)))
  have hwk : w ∈ killedStalk R a hx S.X₁ i := (mem_killedStalk R a hx S.X₁).2 fun l hl ↦
    hSx.ab_injective_f (((stalkMap_stalkSMul R a hx S.X₁ S.f l w).trans
      ((congrArg (stalkSMul R a hx S.X₂ l) hw).trans
        ((mem_killedStalk R a hx S.X₂).1 (sub_mem hy
          (stalkSMul_mem_killedStalk R a hc hx S.X₂ i hy')) l hl))).trans (map_zero _).symm)
  obtain ⟨w', hw', rfl⟩ := h₁ i hi w hwk
  refine ⟨y' + (SheafOfModules.stalkAb R x).map S.f w',
    add_mem hy' (stalkMap_mem_killedStalk R a hx i S.f hw'), ?_⟩
  rw [map_add, ← stalkMap_stalkSMul]
  exact (congrArg (stalkSMul R a hx S.X₂ i y' + ·) hw).trans (add_sub_cancel _ _)

end Stalk

variable (T : RelativeBimodule (𝟙 X) R.obj R'.obj) (d : ℕ)

/-- On the germs of `M` every presenting family acts surjectively below level `k`. -/
def homCoregularBelow (k : ℕ) : ObjectProperty (SheafOfModules.{u} R) := fun M ↦
  ∀ ⦃x : X⦄ ⦃U : Opens X⦄ (hx : x ∈ U) (e : T.carrier.obj (op U))
    (a : Fin d → R.obj.obj (op U)), IsPresentedBy T e a → (∀ i i', Commute (a i) (a i')) →
      IsLocallyRightRegular R a → IsStalkCoregularBelow a hx k M

/-- On the germs of `M` every presenting family acts surjectively at every level. -/
abbrev homCoregular : ObjectProperty (SheafOfModules.{u} R) := homCoregularBelow T d d

variable {T d}

/-- A sheaf isomorphic to one in the class is in it. -/
theorem homCoregularBelow_of_iso {k : ℕ} {M N : SheafOfModules.{u} R} (i : M ≅ N)
    (hM : homCoregularBelow T d k M) : homCoregularBelow T d k N :=
  fun x U hx e a hT hc hreg l hl t ht ↦ by
    obtain ⟨t', ht', h⟩ := hM hx e a hT hc hreg l hl _ (stalkMap_mem_killedStalk R a hx l i.inv ht)
    refine ⟨_, stalkMap_mem_killedStalk R a hx l i.hom ht', ?_⟩
    rw [← stalkMap_stalkSMul, h]
    exact ConcreteCategory.congr_hom (((SheafOfModules.stalkAb R x).mapIso i).inv_hom_id) t

variable (h : ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (e : T.carrier.obj (op U))
    (a : Fin d → R.obj.obj (op U)),
    IsPresentedBy T e a ∧ (∀ i i', Commute (a i) (a i')) ∧ IsLocallyRightRegular R a)

include h in
/-- **The class is adapted to `Hom(T, -)`.** -/
theorem isAcyclicClass_homCoregular : T.sheafHom.IsAcyclicClass (homCoregular T d) where
  of_isZero {M} hM x U hx e a _ _ _ i _ t _ := by
    have := AddCommGrpCat.subsingleton_of_isZero ((SheafOfModules.stalkAb R x).map_isZero hM)
    exact ⟨0, zero_mem _, Subsingleton.elim _ _⟩
  of_injective M _ x U hx e a _ hc hreg i _ t ht := exists_stalkSMul_eq R a hc hreg hx M i ht
  of_iso := homCoregularBelow_of_iso
  biprod {M N} hM hN x U hx e a hT hc hreg :=
    isStalkCoregularBelow_X₂ hx hc
      (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact (hM hx e a hT hc hreg)
      (hN hx e a hT hc hreg)
  epi_map {S} hS h₁ := Preadditive.epi_of_cancel_zero _ fun g hg ↦
    SheafOfModules.hom_ext_stalkAb fun x ↦ by
      obtain ⟨U, hx, e, a, hT, hc, hreg⟩ := h x
      have : Epi ((SheafOfModules.stalkAb R' x).map (T.sheafHom.map S.g)) :=
        (AddCommGrpCat.epi_iff_surjective _).2 fun t ↦ by
          obtain ⟨y, hy, hyt⟩ := exists_killedStalk_map_eq hx hc hS (h₁ hx e a hT hc hreg) d
            le_rfl le_rfl _ (hT.homEvalGerm_mem hx S.X₃ t)
          obtain ⟨s, rfl⟩ := hT.exists_homEvalGerm_eq hx S.X₂ hy
          exact ⟨s, hT.injective_homEvalGerm hx S.X₃
            ((homEvalGerm_natural e hx S.X₂ S.g s).trans hyt)⟩
      rw [Functor.map_zero, ← cancel_epi ((SheafOfModules.stalkAb R' x).map (T.sheafHom.map S.g)),
        comp_zero, ← Functor.map_comp, hg, Functor.map_zero]
  of_shortExact {S} hS h₁ h₂ x U hx e a hT hc hreg i hi :=
    isStalkCoregularBelow_X₃ hx hc hS (h₁ hx e a hT hc hreg)
      (fun l _ ↦ h₂ hx e a hT hc hreg l l.2) i (hi.trans d.lt_succ_self)

theorem cosyzygiesIn_homCoregular_of_below :
    ∀ {n k : ℕ}, n + k = d → ∀ {M : SheafOfModules.{u} R}, homCoregularBelow T d k M →
      (homCoregular T d).CosyzygiesIn n M
  | 0, k, hk, M, hM => by
    obtain rfl : k = d := (Nat.zero_add k).symm.trans hk
    exact hM
  | n + 1, k, hk, M, hM => fun Y Z i p w hS hY ↦
    cosyzygiesIn_homCoregular_of_below (k := k + 1) (by omega)
      fun x U hx e a hT hc hreg ↦ isStalkCoregularBelow_X₃ hx hc hS (hM hx e a hT hc hreg)
        fun l _ ↦ hY hx e a hT hc hreg l l.2

/-- **Amplitude `≤ d`.** Every `d`-th cosyzygy by sheaves of the class is in it. -/
theorem cosyzygiesIn_homCoregular (M : SheafOfModules.{u} R) :
    (homCoregular T d).CosyzygiesIn d M :=
  cosyzygiesIn_homCoregular_of_below (k := 0) rfl
    fun _ _ _ _ _ _ _ _ _ hi ↦ absurd hi (Nat.not_lt_zero _)

end ClassicalLanglands.SixOperations.SheafRightQuotient

end

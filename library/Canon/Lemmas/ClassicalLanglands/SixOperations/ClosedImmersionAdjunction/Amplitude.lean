import Canon.Lemmas.Algebra.Homology.AcyclicAmplitude
import Canon.Lemmas.ClassicalLanglands.SixOperations.KashiwaraUnitStalk

/-!
# Homomorphisms out of a presented bimodule have amplitude the number of sections

Let a bimodule `T` be presented near every point by `d` commuting sections, regular on the right.
The modules on whose germs these sections act coregularly are adapted to `Hom(T, -)`, and in every
exact sequence starting with any module and continued by `d` of them the last term is one of them.
So the derived functor of `Hom(T, -)` is computed by complexes of such modules, bounded or not.

## Main results

* `SheafRightQuotient.coregularClass`: the class.
* `SheafRightQuotient.isAcyclicClass_coregularClass`: it is adapted to `Hom(T, -)`.
* `SheafRightQuotient.cosyzygiesIn_coregularClass`: the amplitude.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

open RightQuotient

variable {X : TopCat.{u}} {R R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

section Stalk

variable {U : Opens X} {d : ℕ} {a : Fin d → R.obj.obj (op U)} {x : X} (hx : x ∈ U)

variable (R a) in
/-- The first `k` sections act coregularly on the germs of `M`. -/
def IsCoregularBelow (k : ℕ) (M : SheafOfModules.{u} R) : Prop :=
  ∀ i : Fin d, i.1 < k → ∀ t ∈ killedStalk R a hx M i,
    ∃ t' ∈ killedStalk R a hx M i, stalkSMul R a hx M i t' = t

theorem isCoregularBelow_top {k : ℕ} (hk : d ≤ k) (M : SheafOfModules.{u} R) :
    IsCoregularBelow R a hx k M ↔ IsStalkCoregular R a hx M :=
  ⟨fun h i => h i (i.2.trans_le hk), fun h i _ => h i⟩

variable {S : ShortComplex (SheafOfModules.{u} R)} (hS : S.ShortExact)
include hS

theorem injective_stalkMap_f :
    Function.Injective ((SheafOfModules.stalkAb R x).map S.f) :=
  (AddCommGrpCat.mono_iff_injective _).1 ((SheafOfModules.shortExact_iff_stalkAb S).1 hS x).mono_f

/-- Germs killed by the first `j ≤ k` sections lift through a quotient by a module coregular below
`k`. -/
theorem exists_killedStalk_lift (hc : ∀ i i', Commute (a i) (a i')) {k : ℕ}
    (hA : IsCoregularBelow R a hx k S.X₁) :
    ∀ j ≤ k, j ≤ d → ∀ t ∈ killedStalk R a hx S.X₃ j,
      ∃ s ∈ killedStalk R a hx S.X₂ j, (SheafOfModules.stalkAb R x).map S.g s = t
  | 0, _, _, t, _ => by
    obtain ⟨s, hs⟩ := (AddCommGrpCat.epi_iff_surjective _).1
      ((SheafOfModules.shortExact_iff_stalkAb S).1 hS x).epi_g t
    exact ⟨s, (killedStalk_zero R a hx S.X₂).ge trivial, hs⟩
  | j + 1, hjk, hjd, t, ht => by
    let i : Fin d := ⟨j, hjd⟩
    have ht' := (mem_killedStalk R a hx S.X₃).1 ht
    obtain ⟨s, hs, rfl⟩ := exists_killedStalk_lift hc hA j (Nat.le_of_succ_le hjk)
      (Nat.le_of_succ_le hjd) t (killedStalk_succ_le R a hx S.X₃ j ht)
    have h0 : (SheafOfModules.stalkAb R x).map S.g (stalkSMul R a hx S.X₂ i s) = 0 :=
      (stalkMap_stalkSMul R a hx S.X₂ S.g i s).trans (ht' i j.lt_succ_self)
    obtain ⟨r, hr⟩ := (ShortComplex.ab_exact_iff _).1
      ((SheafOfModules.shortExact_iff_stalkAb S).1 hS x).exact _ h0
    have hr : (SheafOfModules.stalkAb R x).map S.f r = stalkSMul R a hx S.X₂ i s := hr
    have hrk : r ∈ killedStalk R a hx S.X₁ i := (mem_killedStalk R a hx S.X₁).2 fun l hl => by
      refine injective_stalkMap_f hS ((stalkMap_stalkSMul R a hx S.X₁ S.f l r).trans ?_)
      rw [hr, stalkSMul_comm R a hc hx S.X₂ l i, (mem_killedStalk R a hx S.X₂).1 hs l hl,
        map_zero, map_zero]
    obtain ⟨r', hr', hrr'⟩ := hA i hjk r hrk
    refine ⟨s - (SheafOfModules.stalkAb R x).map S.f r',
      (mem_killedStalk R a hx S.X₂).2 fun l hl => ?_, ?_⟩
    · rw [map_sub, ← stalkMap_stalkSMul R a hx S.X₁ S.f l r']
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | h
      · rw [(mem_killedStalk R a hx S.X₁).1 hr' l h, (mem_killedStalk R a hx S.X₂).1 hs l h,
          map_zero, sub_zero]
      · rw [show l = i from Fin.ext h, hrr', hr, sub_self]
    · have hz : (SheafOfModules.stalkAb R x).map S.g ((SheafOfModules.stalkAb R x).map S.f r') = 0 :=
        ConcreteCategory.congr_hom (((SheafOfModules.stalkAb R x).map_comp S.f S.g).symm.trans
          ((congrArg _ S.zero).trans ((SheafOfModules.stalkAb R x).map_zero _ _))) r'
      rw [map_sub, hz, sub_zero]

/-- A quotient of a coregular module by one coregular below `k` is coregular below `k + 1`. -/
theorem IsCoregularBelow.quotient (hc : ∀ i i', Commute (a i) (a i')) {k : ℕ}
    (hA : IsCoregularBelow R a hx k S.X₁) (hB : IsStalkCoregular R a hx S.X₂) :
    IsCoregularBelow R a hx (k + 1) S.X₃ := fun i hi t ht => by
  obtain ⟨s, hs, rfl⟩ := exists_killedStalk_lift hx hS hc hA i (Nat.le_of_lt_succ hi) i.2.le t ht
  obtain ⟨s', hs', hss'⟩ := hB i s hs
  refine ⟨(SheafOfModules.stalkAb R x).map S.g s', stalkMap_mem_killedStalk R a hx i S.g hs', ?_⟩
  rw [← stalkMap_stalkSMul R a hx S.X₂ S.g i s', hss']

end Stalk

variable (T : RelativeBimodule (𝟙 X) R.obj R'.obj) (d : ℕ)
  (A : ∀ (x : X) (U : Opens X), x ∈ U → T.carrier.obj (op U) → (Fin d → R.obj.obj (op U)) → Prop)

/-- `T` is presented near every point by `d` commuting sections, regular on the right, among the
admissible ones `A`. -/
abbrev IsPresentedNear : Prop :=
  ∀ x : X, ∃ (U : Opens X) (hx : x ∈ U) (e : T.carrier.obj (op U))
    (a : Fin d → R.obj.obj (op U)), A x U hx e a ∧
    IsPresentedBy T e a ∧ (∀ i i', Commute (a i) (a i')) ∧ IsLocallyRightRegular R a

/-- The modules on whose germs the sections of every admissible presentation of `T` act
coregularly. -/
def coregularClass : ObjectProperty (SheafOfModules.{u} R) := fun M =>
  ∀ (x : X) (U : Opens X) (hx : x ∈ U) (e : T.carrier.obj (op U))
    (a : Fin d → R.obj.obj (op U)), A x U hx e a → IsPresentedBy T e a →
      (∀ i i', Commute (a i) (a i')) → IsLocallyRightRegular R a → IsStalkCoregular R a hx M

variable {T d A}

theorem coregularClass_of_injective (M : SheafOfModules.{u} R) [Injective M] :
    coregularClass T d A M :=
  fun _ _ hx _ a _ _ hc hreg i _ ht => exists_stalkSMul_eq R a hc hreg hx M i ht

theorem coregularClass_of_isZero {M : SheafOfModules.{u} R} (hM : IsZero M) :
    coregularClass T d A M := fun x _ hx _ a _ _ _ _ i t _ =>
  ⟨0, zero_mem _, ((map_zero (stalkSMul R a hx M i))).trans
    (ConcreteCategory.congr_hom ((IsZero.iff_id_eq_zero _).1
      ((SheafOfModules.stalkAb R x).map_isZero hM)) t).symm⟩

theorem coregularClass_of_iso {M N : SheafOfModules.{u} R} (φ : M ≅ N)
    (hM : coregularClass T d A M) : coregularClass T d A N := fun x U hx e a hA hT hc hreg i t ht => by
  obtain ⟨t', ht', h⟩ := hM x U hx e a hA hT hc hreg i ((SheafOfModules.stalkAb R x).map φ.inv t)
    (stalkMap_mem_killedStalk R a hx i φ.inv ht)
  refine ⟨(SheafOfModules.stalkAb R x).map φ.hom t', stalkMap_mem_killedStalk R a hx i φ.hom ht', ?_⟩
  rw [← stalkMap_stalkSMul R a hx M φ.hom i t', h]
  exact ConcreteCategory.congr_hom ((SheafOfModules.stalkAb R x).mapIso φ).inv_hom_id t

theorem coregularClass_biprod {M N : SheafOfModules.{u} R} (hM : coregularClass T d A M)
    (hN : coregularClass T d A N) : coregularClass T d A (M ⊞ N) :=
  fun x U hx e a hA hT hc hreg i t ht => by
  let F := SheafOfModules.stalkAb R x
  obtain ⟨m, hm, hm'⟩ := hM x U hx e a hA hT hc hreg i (F.map biprod.fst t)
    (stalkMap_mem_killedStalk R a hx i _ ht)
  obtain ⟨n, hn, hn'⟩ := hN x U hx e a hA hT hc hreg i (F.map biprod.snd t)
    (stalkMap_mem_killedStalk R a hx i _ ht)
  refine ⟨F.map biprod.inl m + F.map biprod.inr n,
    add_mem (stalkMap_mem_killedStalk R a hx i _ hm) (stalkMap_mem_killedStalk R a hx i _ hn), ?_⟩
  have e : F.map biprod.fst ≫ F.map biprod.inl + F.map biprod.snd ≫ F.map biprod.inr =
      𝟙 (F.obj (M ⊞ N)) := by
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  refine (map_add _ _ _).trans ((congrArg₂ (· + ·)
    ((stalkMap_stalkSMul R a hx M biprod.inl i m).symm.trans (congrArg (F.map biprod.inl) hm'))
    ((stalkMap_stalkSMul R a hx N biprod.inr i n).symm.trans (congrArg (F.map biprod.inr) hn'))).trans
      (ConcreteCategory.congr_hom e t))

variable (h : IsPresentedNear T d A)
include h

/-- **The class is adapted to `Hom(T, -)`.** -/
theorem isAcyclicClass_coregularClass : T.sheafHom.IsAcyclicClass (coregularClass T d A) where
  of_isZero := coregularClass_of_isZero
  of_injective M _ := coregularClass_of_injective M
  of_iso := coregularClass_of_iso
  biprod := coregularClass_biprod
  epi_map {S} hS hA := Preadditive.epi_of_cancel_zero _ fun g hg =>
    SheafOfModules.hom_ext_stalkAb fun x => by
      have : Epi ((SheafOfModules.stalkAb R' x).map (T.sheafHom.map S.g)) := by
        obtain ⟨U, hx, e, a, hA', hT, hc, hreg⟩ := h x
        refine (AddCommGrpCat.epi_iff_surjective _).2 fun t => ?_
        obtain ⟨s, hs, hst⟩ := exists_killedStalk_lift hx hS hc
          ((isCoregularBelow_top hx le_rfl _).2 (hA x U hx e a hA' hT hc hreg)) d le_rfl le_rfl _
          (hT.homEvalGerm_mem hx S.X₃ t)
        obtain ⟨s', rfl⟩ := hT.exists_homEvalGerm_eq hx S.X₂ hs
        exact ⟨s', hT.injective_homEvalGerm hx S.X₃
          ((homEvalGerm_natural e hx S.X₂ S.g s').trans hst)⟩
      rw [Functor.map_zero, ← cancel_epi ((SheafOfModules.stalkAb R' x).map (T.sheafHom.map S.g)),
        ← Functor.map_comp, hg, Functor.map_zero, comp_zero]
  of_shortExact {S} hS h₁ hB x U hx e a hA hT hc hreg :=
    (isCoregularBelow_top hx d.le_succ _).1 (IsCoregularBelow.quotient hx hS hc
      ((isCoregularBelow_top hx le_rfl _).2 (h₁ x U hx e a hA hT hc hreg))
      (hB x U hx e a hA hT hc hreg))

omit h in
theorem cosyzygiesIn_of_isCoregularBelow : ∀ (j k : ℕ) (M : SheafOfModules.{u} R), k + j = d →
    (∀ (x : X) (U : Opens X) (hx : x ∈ U) (e : T.carrier.obj (op U))
      (a : Fin d → R.obj.obj (op U)), A x U hx e a → IsPresentedBy T e a →
        (∀ i i', Commute (a i) (a i')) →
        IsLocallyRightRegular R a → IsCoregularBelow R a hx k M) →
    (coregularClass T d A).CosyzygiesIn j M
  | 0, k, M, hk, hM => fun x U hx e a hA hT hc hreg =>
    (isCoregularBelow_top hx (by omega) M).1 (hM x U hx e a hA hT hc hreg)
  | j + 1, k, M, hk, hM => fun _ Z _ _ _ hS hY =>
    cosyzygiesIn_of_isCoregularBelow j (k + 1) Z (by omega) fun x U hx e a hA hT hc hreg =>
      IsCoregularBelow.quotient hx hS hc (hM x U hx e a hA hT hc hreg) (hY x U hx e a hA hT hc hreg)

omit h in
/-- **The amplitude**: the `d`-th cosyzygies of every module are in the class. -/
theorem cosyzygiesIn_coregularClass (M : SheafOfModules.{u} R) :
    (coregularClass T d A).CosyzygiesIn d M :=
  cosyzygiesIn_of_isCoregularBelow d 0 M (Nat.zero_add d)
    fun _ _ _ _ _ _ _ _ _ _ hi => absurd hi (Nat.not_lt_zero _)

end ClassicalLanglands.SixOperations.SheafRightQuotient

end

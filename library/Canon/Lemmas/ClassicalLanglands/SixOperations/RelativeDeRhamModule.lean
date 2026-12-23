import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamExt
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Ext out of the quotient of a ring by commuting elements on the right

For pairwise commuting elements `a` of a ring `D` whose right multiplications form a regular
sequence on `D` and whose left multiplications form one on a module `M`, the groups
`Ext^q(D / ∑ D aᵢ, M)` vanish for `q ≠ d`, and `Ext^d` is `M / ∑ aᵢ M`, naturally in `M`.

## Main results

* `RightQuotient.ext_eq_zero`, `RightQuotient.topEquiv`, `RightQuotient.topEquiv_natural`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian

namespace ClassicalLanglands.SixOperations.RightQuotient

variable {D : Type u} [Ring D] {d : ℕ} (a : Fin d → D)

/-- The left ideal spanned by the first `j` of the elements. -/
def leftIdeal (j : ℕ) : Submodule D D :=
  Submodule.span D {x | ∃ i : Fin d, i.1 < j ∧ a i = x}

/-- The first `j` right multiplications, then the next: each is injective on the quotient. -/
def IsRightRegular : Prop :=
  ∀ (i : Fin d) (x : D), x * a i ∈ leftIdeal a i → x ∈ leftIdeal a i

theorem leftIdeal_mono {j j' : ℕ} (h : j ≤ j') : leftIdeal a j ≤ leftIdeal a j' :=
  Submodule.span_mono fun _ ⟨i, hi, hx⟩ => ⟨i, hi.trans_le h, hx⟩

theorem leftIdeal_zero : leftIdeal a 0 = ⊥ :=
  Submodule.span_eq_bot.2 fun _ ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)

theorem leftIdeal_succ (i : Fin d) :
    leftIdeal a (i + 1) = leftIdeal a i ⊔ Submodule.span D {a i} := by
  rw [leftIdeal, leftIdeal, ← Submodule.span_union]
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | h
    · exact Or.inl ⟨l, h, rfl⟩
    · exact Or.inr (congrArg a (Fin.ext h))
  · rintro (⟨l, hl, rfl⟩ | rfl)
    · exact ⟨l, hl.trans (Nat.lt_succ_self _), rfl⟩
    · exact ⟨i, Nat.lt_succ_self _, rfl⟩

variable (hc : ∀ i i', Commute (a i) (a i'))

include hc in
theorem leftIdeal_mul_mem (i : Fin d) (j : ℕ) :
    leftIdeal a j ≤ (leftIdeal a j).comap (LinearMap.toSpanSingleton D D (a i)) := by
  refine Submodule.span_le.2 fun x ⟨l, hl, hx⟩ => ?_
  subst hx
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul,
    (hc l i).eq]
  exact Submodule.smul_mem _ (a i) (Submodule.subset_span ⟨l, hl, rfl⟩)

/-- Right multiplication by one of the elements on a quotient. -/
def mulRight (i : Fin d) (j : ℕ) : (D ⧸ leftIdeal a j) →ₗ[D] (D ⧸ leftIdeal a j) :=
  Submodule.mapQ _ _ (LinearMap.toSpanSingleton D D (a i)) (leftIdeal_mul_mem a hc i j)

theorem mulRight_mk (i : Fin d) (j : ℕ) (x : D) :
    mulRight a hc i j (Submodule.Quotient.mk x) = Submodule.Quotient.mk (x * a i) :=
  rfl

theorem mulRight_comm (i i' : Fin d) (j : ℕ) (x : D ⧸ leftIdeal a j) :
    mulRight a hc i j (mulRight a hc i' j x) = mulRight a hc i' j (mulRight a hc i j x) :=
  Submodule.Quotient.induction_on _ x fun y => by
    change Submodule.Quotient.mk (y * a i' * a i) = Submodule.Quotient.mk (y * a i * a i')
    rw [mul_assoc, mul_assoc, (hc i i').eq]

theorem factor_leftIdeal_mk (j : ℕ) (x : D) :
    Submodule.factor (leftIdeal_mono a j.le_succ) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk x :=
  rfl

theorem mulRight_factor (i : Fin d) (j : ℕ) (x : D ⧸ leftIdeal a j) :
    Submodule.factor (leftIdeal_mono a j.le_succ) (mulRight a hc i j x) =
      mulRight a hc i (j + 1) (Submodule.factor (leftIdeal_mono a j.le_succ) x) :=
  Submodule.Quotient.induction_on _ x fun x => by
    rw [mulRight_mk, factor_leftIdeal_mk, factor_leftIdeal_mk, mulRight_mk]

theorem exact_mulRight_factor (i : Fin d) :
    Function.Exact (mulRight a hc i i) (Submodule.factor (leftIdeal_mono a i.1.le_succ)) := by
  refine fun x => ⟨fun hx => ?_, ?_⟩
  · induction x using Submodule.Quotient.induction_on with | _ x => ?_
    have hx' : x ∈ leftIdeal a (i + 1) := (Submodule.Quotient.mk_eq_zero _).1 hx
    rw [leftIdeal_succ, Submodule.mem_sup] at hx'
    obtain ⟨y, hy, z, hz, rfl⟩ := hx'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨Submodule.Quotient.mk c, (Submodule.Quotient.eq _).2 (by simpa using hy)⟩
  · rintro ⟨y, rfl⟩
    induction y using Submodule.Quotient.induction_on with | _ y => ?_
    exact (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.smul_mem _ y (Submodule.subset_span ⟨i, Nat.lt_succ_self _, rfl⟩))

theorem surjective_factor (j : ℕ) :
    Function.Surjective (Submodule.factor (leftIdeal_mono a j.le_succ)) := fun x =>
  Submodule.Quotient.induction_on _ x fun y => ⟨Submodule.Quotient.mk y, rfl⟩

theorem injective_mulRight {i : Fin d}
    (h : ∀ x, x * a i ∈ leftIdeal a i → x ∈ leftIdeal a i) :
    Function.Injective (mulRight a hc i i) := fun x y hxy => by
  induction x using Submodule.Quotient.induction_on with | _ x => ?_
  induction y using Submodule.Quotient.induction_on with | _ y => ?_
  exact (Submodule.Quotient.eq _).2 (h _ (by rw [sub_mul]; exact (Submodule.Quotient.eq _).1 hxy))

variable (ha : IsRightRegular a)

/-- The quotients of `D` by the first elements, with their right multiplications. -/
def tower : RegularTower (ModuleCat.{u} D) d where
  obj j := ModuleCat.of D (D ⧸ leftIdeal a j)
  endo i j := ModuleCat.ofHom (mulRight a hc i j)
  proj j := ModuleCat.ofHom (Submodule.factor (leftIdeal_mono a j.le_succ))
  endo_proj i j := ModuleCat.hom_ext (LinearMap.ext (mulRight_factor a hc i j))
  endo_comm i i' j := ModuleCat.hom_ext (LinearMap.ext fun x => (mulRight_comm a hc i i' j x).symm)
  endo_proj_self i := ModuleCat.hom_ext (LinearMap.ext fun x =>
    (exact_mulRight_factor a hc i).apply_apply_eq_zero x)
  shortExact i := ModuleCat.shortComplex_shortExact _ (exact_mulRight_factor a hc i)
    (injective_mulRight a hc (ha i)) (surjective_factor a i)

variable (M : ModuleCat.{u} D)

/-- A map out of the first term of the tower is an element. -/
def homEquiv : ((tower a hc ha).obj 0 ⟶ M) ≃+ M where
  toFun f := f.hom (Submodule.Quotient.mk 1)
  invFun m := ModuleCat.ofHom <| (leftIdeal a 0).liftQ (LinearMap.toSpanSingleton D M m)
    (by rw [leftIdeal_zero]; exact bot_le)
  left_inv f := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <| LinearMap.ext fun x => by
    refine (f.hom.map_smul x _).symm.trans (congrArg f.hom ?_)
    exact congrArg Submodule.Quotient.mk (mul_one x)
  right_inv m := one_smul D m
  map_add' _ _ := rfl

theorem homEquiv_endo_comp (i : Fin d) (f : (tower a hc ha).obj 0 ⟶ M) :
    homEquiv a hc ha M ((tower a hc ha).endo i 0 ≫ f) = a i • homEquiv a hc ha M f := by
  refine Eq.trans (congrArg f.hom ?_) (f.hom.map_smul (a i) _)
  exact congrArg Submodule.Quotient.mk ((one_mul (a i)).trans (mul_one (a i)).symm)

/-- The span of the images of the first `j` elements on a module. -/
def imageSpan (j : ℕ) : AddSubgroup M :=
  ⨆ i : {i : Fin d // i.1 < j}, (DistribSMul.toAddMonoidHom M (a i)).range

/-- The left multiplications by the elements form a regular sequence on a module. -/
def IsLeftRegular : Prop :=
  ∀ (i : Fin d) (m : M), a i • m ∈ imageSpan a M i → m ∈ imageSpan a M i

theorem relations_map (j : ℕ) :
    ((tower a hc ha).relations M j).map (homEquiv a hc ha M : _ →+ M) = imageSpan a M j := by
  rw [RegularTower.relations, AddSubgroup.map_iSup, imageSpan]
  refine iSup_congr fun i => ?_
  rw [AddMonoidHom.map_range]
  ext m
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨_, (homEquiv_endo_comp a hc ha M i f).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨(homEquiv a hc ha M).symm x, ?_⟩
    refine (homEquiv_endo_comp a hc ha M i.1 ((homEquiv a hc ha M).symm x)).trans ?_
    exact congrArg (a i • ·) ((homEquiv a hc ha M).apply_symm_apply x)

theorem mem_relations_iff (j : ℕ) (f : (tower a hc ha).obj 0 ⟶ M) :
    f ∈ (tower a hc ha).relations M j ↔ homEquiv a hc ha M f ∈ imageSpan a M j := by
  rw [← relations_map a hc ha M j, AddSubgroup.mem_map]
  exact ⟨fun h => ⟨f, h, rfl⟩, fun ⟨g, hg, h⟩ => (homEquiv a hc ha M).injective h ▸ hg⟩

variable {M}

include hc ha in
theorem isRegularOn (hM : IsLeftRegular a M) : (tower a hc ha).IsRegularOn M := fun i f hf => by
  rw [mem_relations_iff] at hf ⊢
  rw [homEquiv_endo_comp] at hf
  exact hM i _ hf

theorem ext_free_eq_zero (q : ℕ) (hq : q ≠ 0) (x : Ext ((tower a hc ha).obj 0) M q) : x = 0 := by
  have : Module.Projective D (D ⧸ leftIdeal a 0) :=
    Module.Projective.of_equiv ((leftIdeal a 0).quotEquivOfEqBot (leftIdeal_zero a)).symm
  have : Projective (ModuleCat.of D (D ⧸ leftIdeal a 0)) :=
    ModuleCat.projective_of_categoryTheory_projective _
  obtain ⟨q, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  exact Ext.eq_zero_of_projective (P := ModuleCat.of D (D ⧸ leftIdeal a 0)) x

include hc ha in
/-- `Ext^q(D / ∑ D aᵢ, M)` vanishes away from degree `d`. -/
theorem ext_eq_zero (hM : IsLeftRegular a M) {q : ℕ} (hq : q ≠ d)
    (x : Ext (ModuleCat.of D (D ⧸ leftIdeal a d)) M q) : x = 0 :=
  (tower a hc ha).ext_eq_zero (ext_free_eq_zero a hc ha) (isRegularOn a hc ha hM) hq x

/-- `Ext^d(D / ∑ D aᵢ, M)` is `M / ∑ aᵢ M`. -/
def topEquiv (hM : IsLeftRegular a M) :
    M ⧸ imageSpan a M d ≃+ Ext (ModuleCat.of D (D ⧸ leftIdeal a d)) M d :=
  (QuotientAddGroup.congr _ _ (homEquiv a hc ha M) (relations_map a hc ha M d)).symm.trans
    ((tower a hc ha).topEquiv (ext_free_eq_zero a hc ha) (isRegularOn a hc ha hM))

theorem imageSpan_map {M' : ModuleCat.{u} D} (g : M ⟶ M') (j : ℕ) :
    imageSpan a M j ≤ (imageSpan a M' j).comap g.hom.toAddMonoidHom := by
  refine iSup_le fun i => ?_
  rintro _ ⟨m, rfl⟩
  exact AddSubgroup.mem_iSup_of_mem i ⟨g.hom m, (g.hom.map_smul _ _).symm⟩

/-- `topEquiv` is natural in `M`. -/
theorem topEquiv_natural {M' : ModuleCat.{u} D} (g : M ⟶ M') (hM : IsLeftRegular a M)
    (hM' : IsLeftRegular a M') (m : M ⧸ imageSpan a M d) :
    (topEquiv a hc ha hM m).comp (Ext.mk₀ g) (add_zero d) =
      topEquiv a hc ha hM' (QuotientAddGroup.map (imageSpan a M d) (imageSpan a M' d)
        g.hom.toAddMonoidHom (imageSpan_map a g d) m) := by
  obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective m
  refine ((tower a hc ha).topMap_natural g d le_rfl _).trans ?_
  exact congrArg ((tower a hc ha).topMap M' d le_rfl)
    ((homEquiv a hc ha M').eq_symm_apply.2
      (congrArg g.hom (show (1 : D) • m = m from one_smul D m)))

end ClassicalLanglands.SixOperations.RightQuotient

end

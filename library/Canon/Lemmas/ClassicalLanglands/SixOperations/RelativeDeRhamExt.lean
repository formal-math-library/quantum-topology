import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Homomorphisms out of a quotient by a regular sequence, derived

Let `K 0 → K 1 → ⋯ → K d` be quotients in an abelian category, each by one of `d` commuting
endomorphisms of `K 0` which is injective where it is divided out, and let `M` be an object with
`Ext^q(K 0, M) = 0` for `q ≠ 0` on whose `Hom(K 0, M)` the endomorphisms form a regular sequence.
Then `Ext^q(K d, M) = 0` for `q ≠ d`, and `Ext^d(K d, M)` is the quotient of `Hom(K 0, M)` by the
images of the endomorphisms, naturally in `M`. For the derivations of the fibres of a projection
this is the relative de Rham cohomology seen as `Ext` out of the transfer module.

## Main results

* `RegularTower.ext_eq_zero`: vanishing away from degree `d`.
* `RegularTower.topEquiv`, `RegularTower.topEquiv_natural`: the group in degree `d`.
-/

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Abelian

namespace ClassicalLanglands.SixOperations

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Successive quotients of an object by commuting endomorphisms, each injective on the quotient
by those before it. -/
structure RegularTower (C : Type u) [Category.{v} C] [Abelian C] (d : ℕ) where
  /-- The quotient by the first `j` endomorphisms. -/
  obj : ℕ → C
  /-- The endomorphisms on each quotient. -/
  endo : Fin d → ∀ j, obj j ⟶ obj j
  /-- The quotient maps. -/
  proj : ∀ j, obj j ⟶ obj (j + 1)
  endo_proj : ∀ i j, endo i j ≫ proj j = proj j ≫ endo i (j + 1)
  endo_comm : ∀ i i' j, endo i j ≫ endo i' j = endo i' j ≫ endo i j
  endo_proj_self : ∀ i : Fin d, endo i i ≫ proj i = 0
  shortExact : ∀ i : Fin d, (ShortComplex.mk (endo i i) (proj i) (endo_proj_self i)).ShortExact

namespace RegularTower

variable {d : ℕ} (T : RegularTower C d)

variable (M : C)

/-- The subgroup spanned by the images of the first `j` endomorphisms on `Hom(K 0, M)`. -/
def relations (j : ℕ) : AddSubgroup (T.obj 0 ⟶ M) :=
  ⨆ i : {i : Fin d // i.1 < j}, (Preadditive.leftComp M (T.endo i 0)).range

theorem relations_zero : T.relations M 0 = ⊥ :=
  iSup_eq_bot.2 fun i => absurd i.2 (Nat.not_lt_zero _)

theorem relations_succ (i : Fin d) :
    T.relations M (i + 1) = T.relations M i ⊔ (Preadditive.leftComp M (T.endo i 0)).range := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (iSup_le fun l => ?_) ?_)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 l.2 with h | h
    · exact le_sup_of_le_left (le_iSup_of_le ⟨l.1, h⟩ le_rfl)
    · rw [Fin.ext h]
      exact le_sup_right
  · exact le_iSup_of_le ⟨l.1, l.2.trans (Nat.lt_succ_self _)⟩ le_rfl
  · exact le_iSup_of_le ⟨i, Nat.lt_succ_self _⟩ le_rfl

/-- The endomorphisms form a regular sequence on `Hom(K 0, M)`. -/
def IsRegularOn : Prop :=
  ∀ (i : Fin d) (f : T.obj 0 ⟶ M), T.endo i 0 ≫ f ∈ T.relations M i → f ∈ T.relations M i

variable {M} in
/-- The images of the endomorphisms are preserved by maps of the coefficients. -/
theorem rightComp_mem_relations {M' : C} (g : M ⟶ M') {j : ℕ} {f : T.obj 0 ⟶ M}
    (hf : f ∈ T.relations M j) : f ≫ g ∈ T.relations M' j := by
  refine (iSup_le fun i => ?_ :
    T.relations M j ≤ (T.relations M' j).comap (Preadditive.rightComp (T.obj 0) g)) hf
  rintro _ ⟨h, rfl⟩
  refine AddSubgroup.mem_iSup_of_mem i ⟨h ≫ g, ?_⟩
  exact (Category.assoc _ _ _).symm

/-- The quotient map from the first object of the tower. -/
def fromZero : ∀ j, T.obj 0 ⟶ T.obj j
  | 0 => 𝟙 _
  | j + 1 => fromZero j ≫ T.proj j

theorem endo_fromZero (i : Fin d) : ∀ j, T.endo i 0 ≫ T.fromZero j = T.fromZero j ≫ T.endo i j
  | 0 => by simp [fromZero]
  | j + 1 => by
    rw [fromZero, Category.assoc, ← T.endo_proj, ← Category.assoc, endo_fromZero i j,
      Category.assoc]

theorem epi_fromZero : ∀ j, j ≤ d → Epi (T.fromZero j)
  | 0, _ => by rw [fromZero]; infer_instance
  | j + 1, h => by
    have := epi_fromZero j (Nat.le_of_succ_le h)
    have : Epi (T.proj j) := (T.shortExact ⟨j, h⟩).epi_g
    rw [fromZero]
    exact epi_comp _ _

/-- A map out of the first object factors through the `j`-th exactly when the first `j`
endomorphisms kill it. -/
theorem exists_fromZero_comp_iff {N : C} (f : T.obj 0 ⟶ N) : ∀ j, j ≤ d →
    ((∃ g, T.fromZero j ≫ g = f) ↔ ∀ i : Fin d, i.1 < j → T.endo i 0 ≫ f = 0)
  | 0, _ => ⟨fun _ i hi => absurd hi (Nat.not_lt_zero _), fun _ => ⟨f, Category.id_comp f⟩⟩
  | j + 1, h => by
    have ih := exists_fromZero_comp_iff f j (Nat.le_of_succ_le h)
    let i₀ : Fin d := ⟨j, h⟩
    constructor
    · rintro ⟨g, rfl⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
      · exact ih.1 ⟨T.proj j ≫ g, (Category.assoc _ _ _).symm⟩ i hlt
      · obtain rfl : i = i₀ := Fin.ext heq
        rw [← Category.assoc, fromZero, ← Category.assoc, endo_fromZero,
          Category.assoc (T.fromZero j),
          show T.endo i₀ j ≫ T.proj j = 0 from T.endo_proj_self i₀, Limits.comp_zero,
          Limits.zero_comp]
    · intro hf
      obtain ⟨g, hg⟩ := ih.2 fun i hi => hf i (hi.trans (Nat.lt_succ_self j))
      have : Epi (T.proj j) := (T.shortExact i₀).epi_g
      have := T.epi_fromZero j (Nat.le_of_succ_le h)
      have hw : T.endo i₀ j ≫ g = 0 := by
        rw [← cancel_epi (T.fromZero j), ← Category.assoc, ← endo_fromZero, Category.assoc, hg,
          Limits.comp_zero]
        exact hf i₀ (Nat.lt_succ_self j)
      exact ⟨(T.shortExact i₀).exact.desc g hw,
        (Category.assoc _ _ _).trans ((congrArg (T.fromZero j ≫ ·)
          ((T.shortExact i₀).exact.g_desc g hw)).trans hg)⟩

variable [HasExt.{w} C]

/-- The iterated extension class of the tower. -/
def cls : ∀ j, j ≤ d → Ext (T.obj j) (T.obj 0) j
  | 0, _ => Ext.mk₀ (𝟙 _)
  | j + 1, h => (T.shortExact ⟨j, h⟩).extClass.comp (cls j (Nat.le_of_succ_le h)) (add_comm 1 j)

/-- The iterated extension class commutes with endomorphisms of the whole tower. -/
theorem hom_cls (e : ∀ j, T.obj j ⟶ T.obj j) (hproj : ∀ j, e j ≫ T.proj j = T.proj j ≫ e (j + 1))
    (hendo : ∀ (i : Fin d) (j : ℕ), e j ≫ T.endo i j = T.endo i j ≫ e j) :
    ∀ (j : ℕ) (hj : j ≤ d), (Ext.mk₀ (e j)).comp (T.cls j hj) (zero_add j) =
      (T.cls j hj).comp (Ext.mk₀ (e 0)) (add_zero j)
  | 0, _ => by simp [cls]
  | j + 1, hj => by
    have nat := ShortComplex.ShortExact.extClass_naturality (T.shortExact ⟨j, hj⟩)
      (T.shortExact ⟨j, hj⟩)
      { τ₁ := e j
        τ₂ := e j
        τ₃ := e (j + 1)
        comm₁₂ := hendo ⟨j, hj⟩ j
        comm₂₃ := hproj j }
    rw [cls, ← Ext.comp_assoc (Ext.mk₀ (e (j + 1))) _ _ (zero_add 1) (add_comm 1 j)
        (by lia), ← nat, Ext.comp_assoc _ _ _ (add_zero 1) (zero_add j) (by lia),
      hom_cls e hproj hendo j, Ext.comp_assoc_of_third_deg_zero]

/-- The iterated extension class commutes with the endomorphisms. -/
theorem endo_cls (i : Fin d) (j : ℕ) (hj : j ≤ d) :
    (Ext.mk₀ (T.endo i j)).comp (T.cls j hj) (zero_add j) =
      (T.cls j hj).comp (Ext.mk₀ (T.endo i 0)) (add_zero j) :=
  T.hom_cls (T.endo i) (T.endo_proj i) (fun l k => T.endo_comm i l k) j hj

/-- `f` followed by the iterated extension class. -/
def topMap (j : ℕ) (hj : j ≤ d) : (T.obj 0 ⟶ M) →+ Ext (T.obj j) M j :=
  ((T.cls j hj).precomp M (add_zero j)).comp Ext.addEquiv₀.symm.toAddMonoidHom

theorem topMap_apply (j : ℕ) (hj : j ≤ d) (f : T.obj 0 ⟶ M) :
    T.topMap M j hj f = (T.cls j hj).comp (Ext.mk₀ f) (add_zero j) :=
  rfl

theorem endo_topMap (i : Fin d) (j : ℕ) (hj : j ≤ d) (f : T.obj 0 ⟶ M) :
    (Ext.mk₀ (T.endo i j)).comp (T.topMap M j hj f) (zero_add j) =
      T.topMap M j hj (T.endo i 0 ≫ f) := by
  rw [topMap_apply, topMap_apply, ← Ext.comp_assoc _ _ _ (zero_add j) (add_zero j) (by lia),
    endo_cls, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

/-- Endomorphisms of the whole tower act on the top map through the first object. -/
theorem hom_topMap (e : ∀ j, T.obj j ⟶ T.obj j) (hproj : ∀ j, e j ≫ T.proj j = T.proj j ≫ e (j + 1))
    (hendo : ∀ (i : Fin d) (j : ℕ), e j ≫ T.endo i j = T.endo i j ≫ e j)
    (j : ℕ) (hj : j ≤ d) (f : T.obj 0 ⟶ M) :
    (Ext.mk₀ (e j)).comp (T.topMap M j hj f) (zero_add j) = T.topMap M j hj (e 0 ≫ f) := by
  rw [topMap_apply, topMap_apply, ← Ext.comp_assoc _ _ _ (zero_add j) (add_zero j) (by lia),
    T.hom_cls e hproj hendo, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

theorem topMap_succ (i : Fin d) (f : T.obj 0 ⟶ M) :
    T.topMap M (i + 1) i.2 f =
      (T.shortExact i).extClass.comp (T.topMap M i i.2.le f) (add_comm 1 i.1) := by
  rw [topMap_apply, topMap_apply, cls, Ext.comp_assoc_of_third_deg_zero]

variable {M}

/-- The groups `Ext(K j, M)`: zero away from degree `j`, and the quotient by the relations
there. -/
theorem ext_tower (hM : ∀ q, q ≠ 0 → ∀ x : Ext (T.obj 0) M q, x = 0) (hreg : T.IsRegularOn M) :
    ∀ (j : ℕ) (hj : j ≤ d), (∀ q, q ≠ j → ∀ x : Ext (T.obj j) M q, x = 0) ∧
      Function.Surjective (T.topMap M j hj) ∧ (T.topMap M j hj).ker = T.relations M j
  | 0, hj => by
    refine ⟨hM, fun x => ⟨Ext.addEquiv₀ x, by simp [topMap_apply, cls]⟩, ?_⟩
    ext f
    simp [topMap_apply, cls, relations_zero]
  | j + 1, hj => by
    obtain ⟨hvan, hsurj, hker⟩ := ext_tower hM hreg j (Nat.le_of_succ_le hj)
    let i : Fin d := ⟨j, hj⟩
    have hS := T.shortExact i
    have : Epi (T.proj j) := hS.epi_g
    refine ⟨fun q hq x => ?_, fun x => ?_, le_antisymm (fun f hf => ?_) ?_⟩
    · have h0 : (Ext.mk₀ (T.proj j)).comp x (zero_add q) = 0 := by
        by_cases hqj : q = j
        · subst hqj
          obtain ⟨f, hf⟩ := hsurj ((Ext.mk₀ (T.proj q)).comp x (zero_add q))
          have h := congrArg (fun y => (Ext.mk₀ (T.endo i q)).comp y (zero_add q)) hf
          simp only [endo_topMap, Ext.mk₀_comp_mk₀_assoc] at h
          rw [show T.endo i q ≫ T.proj q = 0 from T.endo_proj_self i, Ext.mk₀_zero, Ext.zero_comp,
            ← AddMonoidHom.mem_ker, hker] at h
          rw [← hf, ← AddMonoidHom.mem_ker, hker]
          exact hreg i f h
        · exact hvan q hqj _
      rcases q with _ | q
      · refine Ext.precomp_mk₀_injective_of_epi M (T.proj j) ?_
        rw [map_zero]
        exact h0
      · obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS M x h0 (add_comm 1 q)
        rw [hvan q (fun h => hq (by rw [h])) y, Ext.comp_zero]
    · obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS M x
        (hvan (j + 1) (Nat.succ_ne_self j) _) (add_comm 1 j)
      obtain ⟨f, rfl⟩ := hsurj y
      exact ⟨f, T.topMap_succ M i f⟩
    · obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS M (T.topMap M j _ f) (add_comm 1 j)
        ((T.topMap_succ M i f).symm.trans hf)
      obtain ⟨g, rfl⟩ := hsurj y
      rw [endo_topMap] at hy
      refine (T.relations_succ M i).ge ?_
      rw [← sub_add_cancel f (T.endo i 0 ≫ g)]
      refine AddSubgroup.add_mem_sup ?_ ⟨g, rfl⟩
      rw [← hker, AddMonoidHom.mem_ker, map_sub, hy, sub_self]
    · refine (T.relations_succ M i).le.trans (sup_le (hker.ge.trans fun f hf => ?_) ?_)
      · rw [AddMonoidHom.mem_ker] at hf ⊢
        rw [T.topMap_succ M i, hf, Ext.comp_zero]
      · rintro _ ⟨g, rfl⟩
        rw [AddMonoidHom.mem_ker, T.topMap_succ M i]
        change hS.extClass.comp (T.topMap M j _ (T.endo i 0 ≫ g)) _ = 0
        rw [← endo_topMap]
        exact hS.extClass_comp_assoc _

/-- `Ext(K d, M)` vanishes away from degree `d`. -/
theorem ext_eq_zero (hM : ∀ q, q ≠ 0 → ∀ x : Ext (T.obj 0) M q, x = 0) (hreg : T.IsRegularOn M)
    {q : ℕ} (hq : q ≠ d) (x : Ext (T.obj d) M q) : x = 0 :=
  (T.ext_tower hM hreg d le_rfl).1 q hq x

/-- `Ext^d(K d, M)` is the quotient of `Hom(K 0, M)` by the images of the endomorphisms. -/
def topEquiv (hM : ∀ q, q ≠ 0 → ∀ x : Ext (T.obj 0) M q, x = 0) (hreg : T.IsRegularOn M) :
    (T.obj 0 ⟶ M) ⧸ T.relations M d ≃+ Ext (T.obj d) M d :=
  (QuotientAddGroup.quotientAddEquivOfEq (T.ext_tower hM hreg d le_rfl).2.2.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (T.ext_tower hM hreg d le_rfl).2.1)

theorem topEquiv_mk (hM : ∀ q, q ≠ 0 → ∀ x : Ext (T.obj 0) M q, x = 0) (hreg : T.IsRegularOn M)
    (f : T.obj 0 ⟶ M) :
    T.topEquiv hM hreg (QuotientAddGroup.mk f) = T.topMap M d le_rfl f :=
  rfl

/-- The description of `Ext^d(K d, M)` is natural in `M`. -/
theorem topMap_natural {M' : C} (g : M ⟶ M') (j : ℕ) (hj : j ≤ d) (f : T.obj 0 ⟶ M) :
    (T.topMap M j hj f).comp (Ext.mk₀ g) (add_zero j) = T.topMap M' j hj (f ≫ g) := by
  rw [topMap_apply, topMap_apply, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

/-- `topEquiv` is natural in `M`. -/
theorem topEquiv_natural {M' : C} (g : M ⟶ M')
    (hM : ∀ q, q ≠ 0 → ∀ x : Ext (T.obj 0) M q, x = 0) (hreg : T.IsRegularOn M)
    (hM' : ∀ q, q ≠ 0 → ∀ x : Ext (T.obj 0) M' q, x = 0) (hreg' : T.IsRegularOn M')
    (f : (T.obj 0 ⟶ M) ⧸ T.relations M d) :
    (T.topEquiv hM hreg f).comp (Ext.mk₀ g) (add_zero d) =
      T.topEquiv hM' hreg' (QuotientAddGroup.map (T.relations M d) (T.relations M' d)
        (Preadditive.rightComp (T.obj 0) g) (fun _ h => T.rightComp_mem_relations g h) f) := by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective f
  exact T.topMap_natural g d le_rfl f

end RegularTower

end ClassicalLanglands.SixOperations

end

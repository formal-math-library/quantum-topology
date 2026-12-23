/-
Bar complexes under a change of the linear categories.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Derived
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.TensorCoproducts

/-!
# Bar complexes under a change of the linear categories

Linear functors `e : C ⥤ C'` and `f : D ⥤ D'` and a map `κ` of bimodules from `K` to `K'` read
along them give a natural map from the bar complex of `K` of a restricted module to the bar
complex of `K'`, restricted.  It is an isomorphism if `e` is bijective on objects and fully
faithful and `κ` is an isomorphism.

## Main definitions and results

* `CategoryTheory.Linear.RightModule.familySumReindex`
* `CategoryTheory.Linear.RightModule.barReindex`, `isIso_barReindex`
-/

universe v

open CategoryTheory Limits TensorProduct DirectSum

noncomputable section

/-- A sum of bijective maps along a bijection of the indices is bijective. -/
theorem DirectSum.bijective_toModule_lof_comp {R : Type*} [CommSemiring R] {ι ι' : Type*}
    [DecidableEq ι] [DecidableEq ι'] {M : ι → Type*} {N : ι' → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ j, AddCommMonoid (N j)]
    [∀ j, Module R (N j)] (e : ι → ι') (he : Function.Bijective e)
    (g : ∀ i, M i →ₗ[R] N (e i)) (hg : ∀ i, Function.Bijective (g i)) :
    Function.Bijective
      (DirectSum.toModule R ι (⨁ j, N j) fun i => DirectSum.lof R ι' N (e i) ∘ₗ g i) := by
  constructor
  · have key (w : ⨁ i, M i) (i : ι) :
        DirectSum.component R ι' N (e i)
          (DirectSum.toModule R ι _ (fun i => DirectSum.lof R ι' N (e i) ∘ₗ g i) w) =
          g i (DirectSum.component R ι M i w) := by
      induction w using DirectSum.induction_on with
      | zero => simp
      | of j x =>
        rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof, LinearMap.comp_apply]
        by_cases h : j = i
        · subst h
          rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
        · rw [DirectSum.component.of, DirectSum.component.of, dif_neg h,
            dif_neg fun h' => h (he.1 h'), map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
    intro v w h
    exact DirectSum.ext_component R fun i => (hg i).1 <| by rw [← key, ← key, h]
  · intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | of j x =>
      obtain ⟨i, rfl⟩ := he.2 j
      obtain ⟨x', rfl⟩ := (hg i).2 x
      exact ⟨DirectSum.lof R ι M i x', by rw [DirectSum.toModule_lof]; rfl⟩
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add _ _ _⟩

section Step

open CategoryTheory AugmentedResolution

variable {V V' W W' : Type*} [Category V] [Category V'] [Category W] [Category W'] [Preadditive V]
  [Preadditive V'] [Preadditive W] [Preadditive W'] {R : V' ⥤ V} [R.Additive] {G : V ⥤ V}
  {G' : V' ⥤ V'} (γ : R ⋙ G ⟶ G' ⋙ R) {Y : V} {P : V'}
  {d : G.obj Y ⟶ Y} {d' : G'.obj P ⟶ P} {ρ : Y ⟶ R.obj P}

/-- A step of the augmented resolutions is compatible with a map of endofunctors. -/
theorem AugmentedResolution.map_step_reindex {ε : G ⟶ 𝟭 V} {ε' : G' ⟶ 𝟭 V'}
    (hε : ∀ X, γ.app X ≫ R.map (ε'.app X) = ε.app (R.obj X))
    (h : (G.map ρ ≫ γ.app P) ≫ R.map d' = d ≫ ρ) :
    (G.map (G.map ρ ≫ γ.app P) ≫ γ.app (G'.obj P)) ≫ R.map (step ε' d') =
      step ε d ≫ G.map ρ ≫ γ.app P := by
  have h1 : G.map (G.map ρ ≫ γ.app P) ≫ ε.app (R.obj (G'.obj P)) =
      ε.app (G.obj Y) ≫ G.map ρ ≫ γ.app P := ε.naturality (G.map ρ ≫ γ.app P)
  rw [step, step, R.map_sub, Preadditive.comp_sub, Preadditive.sub_comp, aug, aug, Category.assoc,
    hε, h1, Category.assoc, ← Functor.comp_map G' R, ← γ.naturality, Functor.comp_map,
    ← G.map_comp_assoc, h, G.map_comp_assoc]

omit [Preadditive V] [Preadditive V'] [R.Additive] in
/-- A differential of bar type is compatible with a map of endofunctors. -/
theorem AugmentedResolution.map_act_sub_reindex {F : V ⥤ W} {F' : V' ⥤ W'} {Q : W' ⥤ W}
    [Q.Additive] (σ : R ⋙ F ⟶ F' ⋙ Q) (act : ∀ X, F.obj (G.obj X) ⟶ F.obj X)
    (act' : ∀ X, F'.obj (G'.obj X) ⟶ F'.obj X)
    (hact : ∀ {X X' : V} (u : X ⟶ X'), F.map (G.map u) ≫ act X' = act X ≫ F.map u)
    (ha : ∀ X, F.map (γ.app X) ≫ σ.app (G'.obj X) ≫ Q.map (act' X) =
      act (R.obj X) ≫ σ.app X)
    (h : (G.map ρ ≫ γ.app P) ≫ R.map d' = d ≫ ρ) :
    (F.map (G.map ρ ≫ γ.app P) ≫ σ.app (G'.obj P)) ≫ Q.map (act' P - F'.map d') =
      (act Y - F.map d) ≫ F.map ρ ≫ σ.app P := by
  have h1 : F.map (G.map ρ) ≫ act (R.obj P) = act Y ≫ F.map ρ := hact ρ
  rw [Q.map_sub, Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, Category.assoc]
  congr 1
  · rw [F.map_comp_assoc, ha, ← Category.assoc, h1, Category.assoc]
  · rw [← Functor.comp_map F' Q, ← σ.naturality, Functor.comp_map, ← F.map_comp_assoc, h,
      F.map_comp_assoc]

end Step

namespace CategoryTheory.Linear.RightModule

open AugmentedResolution (power diff)

variable {k : Type v} [CommRing k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {C' : Type v} [SmallCategory C'] [Preadditive C'] [Linear k C']
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]
  {D' : Type v} [SmallCategory D'] [Preadditive D'] [Linear k D']

variable (e : C ⥤ C') [e.Additive] [e.Linear k] (f : D ⥤ D') [f.Additive] [f.Linear k]

instance (J : Type) : PreservesColimitsOfShape (Discrete J) (restrict (k := k) f) where
  preservesColimit {F} := preservesColimit_of_valueAt (restrict f) fun B =>
    inferInstanceAs (PreservesColimit F (valueAt k (f.obj B)))

section Family

variable {K : C → RightModule k D} {K' : C' → RightModule k D'}
  (κ : ∀ A, K A ⟶ (restrict f).obj (K' (e.obj A)))

/-- A summand of the map of family sums along `e`. -/
def reindexLin (M : RightModule k C') (A : C) (B : D) :
    M.obj.obj (e.obj A) ⊗[k] (K A).obj.obj B →ₗ[k]
      ((familySum K').obj M).obj.obj (f.obj B) :=
  incl K' M (e.obj A) (f.obj B) ∘ₗ LinearMap.lTensor _ ((κ A).hom.app B).hom

open scoped Classical in
/-- The map of family sums along `e`. -/
def familySumReindex : restrict e ⋙ familySum K ⟶ familySum K' ⋙ restrict f where
  app M := ObjectProperty.homMk
    { app := fun B => ModuleCat.ofHom
        (DirectSum.toModule k C _ fun A => reindexLin e f κ M A B)
      naturality := fun B B' g => ModuleCat.hom_ext <| by
        refine DirectSum.linearMap_ext k fun A => TensorProduct.ext' fun x y => ?_
        show DirectSum.toModule k C _ (fun A => reindexLin e f κ M A B')
            (((familySum K).obj ((restrict e).obj M)).obj.map g
              (incl K ((restrict e).obj M) A B (x ⊗ₜ y))) =
          ((familySum K').obj M).obj.map (f.map g)
            (DirectSum.toModule k C _ (fun A => reindexLin e f κ M A B)
              (incl K ((restrict e).obj M) A B (x ⊗ₜ y)))
        rw [familySum_map_incl]
        unfold incl
        erw [DirectSum.toModule_lof, DirectSum.toModule_lof]
        refine Eq.trans ?_ (familySum_map_incl K' M (e.obj A) (f.map g) x _).symm
        exact congrArg (fun z => incl K' M (e.obj A) (f.obj B') (x ⊗ₜ z))
          (ConcreteCategory.congr_hom ((κ A).hom.naturality g) y) }
  naturality {M N} φ := familySum_hom_ext fun A B x y => by
    show DirectSum.toModule k C _ (fun A => reindexLin e f κ N A B)
        (((familySum K).map ((restrict e).map φ)).hom.app B
          (incl K ((restrict e).obj M) A B (x ⊗ₜ y))) =
      ((familySum K').map φ).hom.app (f.obj B)
        (DirectSum.toModule k C _ (fun A => reindexLin e f κ M A B)
          (incl K ((restrict e).obj M) A B (x ⊗ₜ y)))
    rw [familySum_map_app_incl]
    unfold incl
    erw [DirectSum.toModule_lof, DirectSum.toModule_lof]
    exact (familySum_map_app_incl K' φ (e.obj A) (f.obj B) x _).symm

theorem familySumReindex_app_incl (M : RightModule k C') (A : C) (B : D)
    (x : M.obj.obj (e.obj A)) (y : (K A).obj.obj B) :
    ((familySumReindex e f κ).app M).hom.app B (incl K ((restrict e).obj M) A B (x ⊗ₜ y)) =
      incl K' M (e.obj A) (f.obj B) (x ⊗ₜ (κ A).hom.app B y) := by
  classical
  show DirectSum.toModule k C _ (fun A => reindexLin e f κ M A B)
      (incl K ((restrict e).obj M) A B (x ⊗ₜ y)) = _
  unfold incl
  erw [DirectSum.toModule_lof]
  rfl

/-- The map of family sums is invertible if `e` is bijective on objects and `κ` invertible. -/
theorem isIso_familySumReindex (he : Function.Bijective e.obj) [∀ A, IsIso (κ A)] :
    IsIso (familySumReindex e f κ) := by
  have (M : RightModule k C') : IsIso ((familySumReindex e f κ).app M) := by
    rw [← isIso_iff_of_reflects_iso _ (IsLinearCopresheaf k D).ι, NatTrans.isIso_iff_isIso_app]
    intro B
    rw [ConcreteCategory.isIso_iff_bijective]
    classical
    have hκ (A : C) : Function.Bijective
        (LinearMap.lTensor (M.obj.obj (e.obj A)) ((κ A).hom.app B).hom) :=
      have : IsIso ((κ A).hom.app B) :=
        inferInstanceAs (IsIso (((IsLinearCopresheaf k D).ι ⋙
          (evaluation D (ModuleCat k)).obj B).map (κ A)))
      (LinearEquiv.lTensor (M.obj.obj (e.obj A))
        (asIso ((κ A).hom.app B)).toLinearEquiv).bijective
    have key := DirectSum.bijective_toModule_lof_comp (R := k)
      (M := fun A => M.obj.obj (e.obj A) ⊗[k] (K A).obj.obj B)
      (N := fun A' => M.obj.obj A' ⊗[k] (K' A').obj.obj (f.obj B)) e.obj he
      (fun A => LinearMap.lTensor (M.obj.obj (e.obj A)) ((κ A).hom.app B).hom) hκ
    exact key
  exact NatIso.isIso_of_isIso_app _

end Family

/-- The map of free modules on one generator along `e`. -/
def corepReindex (A : C) : corep k A ⟶ (restrict e).obj (corep k (e.obj A)) :=
  ObjectProperty.homMk
    { app := fun _ => ModuleCat.ofHom (e.mapLinearMap k)
      naturality := fun _ _ g => ModuleCat.hom_ext <| LinearMap.ext fun h => e.map_comp h g }

theorem isIso_corepReindex [e.Full] [e.Faithful] (A : C) : IsIso (corepReindex (k := k) e A) := by
  rw [← isIso_iff_of_reflects_iso _ (IsLinearCopresheaf k C).ι, NatTrans.isIso_iff_isIso_app]
  intro B
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨e.map_injective, e.map_surjective⟩

/-- The map of free covers along `e`. -/
def coverReindex : restrict e ⋙ freeCover k C ⟶ freeCover k C' ⋙ restrict e :=
  familySumReindex e e (corepReindex e)

theorem coverReindex_app_incl (M : RightModule k C') (A B : C) (x : M.obj.obj (e.obj A))
    (g : A ⟶ B) :
    ((coverReindex e).app M).hom.app B (incl (corep k) ((restrict e).obj M) A B (x ⊗ₜ g)) =
      incl (corep k) M (e.obj A) (e.obj B) (x ⊗ₜ e.map g) :=
  familySumReindex_app_incl e e (corepReindex e) M A B x g

/-- The map of free covers is compatible with the counits. -/
theorem coverReindex_comp_counit (M : RightModule k C') :
    (coverReindex e).app M ≫ (restrict e).map ((freeCounit k C').app M) =
      (freeCounit k C).app ((restrict e).obj M) :=
  familySum_hom_ext fun A B x g =>
    ((congrArg (fun z => ((freeCounit k C').app M).hom.app (e.obj B) z)
      (coverReindex_app_incl e M A B x g)).trans
        (freeCounit_app_incl M (e.obj A) (e.obj B) x (e.map g))).trans
      (freeCounit_app_incl ((restrict e).obj M) A B x g).symm

/-- The maps of the powers of the free covers along `e`. -/
def powerReindex (M : RightModule k C') :
    ∀ n, power (freeCover k C) ((restrict e).obj M) n ⟶
      (restrict e).obj (power (freeCover k C') M n)
  | 0 => 𝟙 _
  | n + 1 => (freeCover k C).map (powerReindex M n) ≫
      (coverReindex e).app (power (freeCover k C') M n)

theorem powerReindex_naturality {M N : RightModule k C'} (φ : M ⟶ N) :
    ∀ n, powerMap ((restrict e).map φ) n ≫ powerReindex e N n =
      powerReindex e M n ≫ (restrict e).map (powerMap φ n)
  | 0 => (Category.comp_id _).trans (Category.id_comp _).symm
  | n + 1 => by
    show (freeCover k C).map (powerMap ((restrict e).map φ) n) ≫
        (freeCover k C).map (powerReindex e N n) ≫ (coverReindex e).app _ =
      ((freeCover k C).map (powerReindex e M n) ≫ (coverReindex e).app _) ≫
        (restrict e).map ((freeCover k C').map (powerMap φ n))
    rw [← Functor.map_comp_assoc, powerReindex_naturality φ n, Functor.map_comp, Category.assoc,
      Category.assoc]
    exact congrArg ((freeCover k C).map (powerReindex e M n) ≫ ·)
      ((coverReindex e).naturality (powerMap φ n))

/-- The maps of the powers commute with the differentials. -/
theorem powerReindex_comp_diff (M : RightModule k C') :
    ∀ n, powerReindex e M (n + 1) ≫ (restrict e).map (diff M (freeCounit k C') n) =
      diff ((restrict e).obj M) (freeCounit k C) n ≫ powerReindex e M n
  | 0 => by
    show ((freeCover k C).map (𝟙 _) ≫ (coverReindex e).app M) ≫
        (restrict e).map ((freeCounit k C').app M) = (freeCounit k C).app _ ≫ 𝟙 _
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    exact coverReindex_comp_counit e M
  | n + 1 => AugmentedResolution.map_step_reindex (coverReindex e)
      (coverReindex_comp_counit e) (powerReindex_comp_diff M n)

theorem isIso_powerReindex (he : Function.Bijective e.obj) [e.Full] [e.Faithful]
    (M : RightModule k C') : ∀ n, IsIso (powerReindex e M n)
  | 0 => inferInstanceAs (IsIso (𝟙 _))
  | n + 1 => by
    have := isIso_powerReindex he M n
    have := isIso_corepReindex (k := k) e
    have : IsIso (coverReindex (k := k) e) := isIso_familySumReindex e e _ he
    exact inferInstanceAs (IsIso ((freeCover k C).map (powerReindex e M n) ≫
      (coverReindex e).app (power (freeCover k C') M n)))

variable {K : PreBimodule k C D} {K' : PreBimodule k C' D'}
  (κ : K ⟶ e.op ⋙ K' ⋙ restrict f)

/-- The map of sums over a bimodule along `e`. -/
def sumReindex : restrict e ⋙ bimoduleSum K ⟶ bimoduleSum K' ⋙ restrict f :=
  familySumReindex e f fun A => κ.app (Opposite.op A)

variable [IsLinearBimodule K] [IsLinearBimodule K']

/-- The map of sums over bimodules is compatible with the actions. -/
theorem sumReindex_comp_act (M : RightModule k C') :
    (bimoduleSum K).map ((coverReindex e).app M) ≫
        (sumReindex e f κ).app ((freeCover k C').obj M) ≫ (restrict f).map (actMap K' M) =
      actMap K ((restrict e).obj M) ≫ (sumReindex e f κ).app M :=
  freeCover_hom_ext K fun A' A B x g y => by
    let γ : (freeCover k C).obj ((restrict e).obj M) ⟶
        (restrict e).obj ((freeCover k C').obj M) := (coverReindex e).app M
    have h1 : ((bimoduleSum K).map γ).hom.app B
        (incl _ ((freeCover k C).obj ((restrict e).obj M)) A B
          (incl (corep k) ((restrict e).obj M) A' A (x ⊗ₜ g) ⊗ₜ y)) =
      incl _ ((restrict e).obj ((freeCover k C').obj M)) A B
        (incl (corep k) M (e.obj A') (e.obj A) (x ⊗ₜ e.map g) ⊗ₜ y) :=
      (familySum_map_app_incl (fun A => K.obj (Opposite.op A)) γ A B
        (incl (corep k) ((restrict e).obj M) A' A (x ⊗ₜ g)) y).trans
        (congrArg (fun w : ((restrict e).obj ((freeCover k C').obj M)).obj.obj A =>
          incl (fun A => K.obj (Opposite.op A)) ((restrict e).obj ((freeCover k C').obj M)) A B
            (w ⊗ₜ[k] y))
          (coverReindex_app_incl e M A' A x g))
    have h2 := familySumReindex_app_incl (K := fun A => K.obj (Opposite.op A))
      (K' := fun A => K'.obj (Opposite.op A)) e f (fun A => κ.app (Opposite.op A))
      ((freeCover k C').obj M) A B (incl (corep k) M (e.obj A') (e.obj A) (x ⊗ₜ e.map g)) y
    have h3 := bimoduleAct_app_incl K' M (e.obj A') (e.obj A) (f.obj B) x (e.map g)
      ((κ.app (Opposite.op A)).hom.app B y)
    have h4 := bimoduleAct_app_incl K ((restrict e).obj M) A' A B x g y
    have h5 := familySumReindex_app_incl (K := fun A => K.obj (Opposite.op A))
      (K' := fun A => K'.obj (Opposite.op A)) e f (fun A => κ.app (Opposite.op A)) M A' B x
      ((K.map g.op).hom.app B y)
    refine ((congrArg (fun w => ((bimoduleAct K').app M).hom.app (f.obj B)
      (((sumReindex e f κ).app ((freeCover k C').obj M)).hom.app B w)) h1).trans
        ((congrArg (fun w => ((bimoduleAct K').app M).hom.app (f.obj B) w) h2).trans h3)).trans ?_
    refine Eq.trans ?_
      ((congrArg (fun w => ((sumReindex e f κ).app M).hom.app B w) h4).trans h5).symm
    exact congrArg
      (fun z => incl (fun A => K'.obj (Opposite.op A)) M (e.obj A') (f.obj B) (x ⊗ₜ z))
      (ConcreteCategory.congr_hom (congrArg (fun φ => φ.hom.app B) (κ.naturality g.op)) y).symm

/-- A degree of the map of bar complexes. -/
abbrev barReindexTerm (M : RightModule k C') (n : ℕ) :
    (bimoduleSum K).obj (power (freeCover k C) ((restrict e).obj M) n) ⟶
      (restrict f).obj ((bimoduleSum K').obj (power (freeCover k C') M n)) :=
  (bimoduleSum K).map (powerReindex e M n) ≫ (sumReindex e f κ).app (power (freeCover k C') M n)

theorem barReindexTerm_comp_barDiff (M : RightModule k C') (n : ℕ) :
    barReindexTerm e f κ M (n + 1) ≫ (restrict f).map (barDiff K' M n) =
      barDiff K ((restrict e).obj M) n ≫ barReindexTerm e f κ M n :=
  AugmentedResolution.map_act_sub_reindex (coverReindex e) (sumReindex e f κ) (actMap K)
    (actMap K') (fun u => (bimoduleAct K).naturality u) (sumReindex_comp_act e f κ)
    (powerReindex_comp_diff e M n)

/-- The degrees of the map of bar complexes. -/
def barReindexX (M : RightModule k C') :
    ∀ p, barObj K ((restrict e).obj M) p ⟶ (restrict f).obj (barObj K' M p)
  | Int.negSucc n => barReindexTerm e f κ M (n + 1)
  | Int.ofNat 0 => barReindexTerm e f κ M 0
  | Int.ofNat (_ + 1) => 0

theorem barReindexX_comp_barD (M : RightModule k C') :
    ∀ p, barReindexX e f κ M p ≫ (restrict f).map (barD K' M p) =
      barD K ((restrict e).obj M) p ≫ barReindexX e f κ M (p + 1)
  | Int.negSucc (n + 1) => barReindexTerm_comp_barDiff e f κ M (n + 1)
  | Int.negSucc 0 => barReindexTerm_comp_barDiff e f κ M 0
  | Int.ofNat _ => ((congrArg (_ ≫ ·) ((restrict f).map_zero _ _)).trans comp_zero).trans
      zero_comp.symm

omit [IsLinearBimodule K] [IsLinearBimodule K'] in
theorem barReindexTerm_naturality {M N : RightModule k C'} (φ : M ⟶ N) (n : ℕ) :
    (bimoduleSum K).map (powerMap ((restrict e).map φ) n) ≫ barReindexTerm e f κ N n =
      barReindexTerm e f κ M n ≫ (restrict f).map ((bimoduleSum K').map (powerMap φ n)) := by
  rw [barReindexTerm, barReindexTerm, ← Functor.map_comp_assoc, powerReindex_naturality,
    Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((sumReindex e f κ).naturality (powerMap φ n))

omit [IsLinearBimodule K] [IsLinearBimodule K'] in
theorem barReindexX_naturality {M N : RightModule k C'} (φ : M ⟶ N) :
    ∀ p, barHom K ((restrict e).map φ) p ≫ barReindexX e f κ N p =
      barReindexX e f κ M p ≫ (restrict f).map (barHom K' φ p)
  | Int.negSucc n => barReindexTerm_naturality e f κ φ (n + 1)
  | Int.ofNat 0 => barReindexTerm_naturality e f κ φ 0
  | Int.ofNat (_ + 1) => (isZero_zero _).eq_of_src _ _

/-- **The map of bar complexes along a change of the categories.** -/
def barReindex :
    restrict e ⋙ bar K ⟶
      bar K' ⋙ (restrict f).mapHomologicalComplex (ComplexShape.up ℤ) where
  app M :=
    { f := barReindexX e f κ M
      comm' := by
        rintro p _ rfl
        show barReindexX e f κ M p ≫ (restrict f).map (((bar K').obj M).d p (p + 1)) =
          ((bar K).obj ((restrict e).obj M)).d p (p + 1) ≫ barReindexX e f κ M (p + 1)
        rw [show ((bar K').obj M).d p (p + 1) = barD K' M p from CochainComplex.of_d _ _ p,
          show ((bar K).obj ((restrict e).obj M)).d p (p + 1) = barD K ((restrict e).obj M) p from
            CochainComplex.of_d _ _ p]
        exact barReindexX_comp_barD e f κ M p }
  naturality _ _ φ := HomologicalComplex.hom_ext _ _ (barReindexX_naturality e f κ φ)

/-- **The map of bar complexes is invertible** if `e` is bijective on objects and fully faithful
and the map of bimodules is invertible. -/
theorem isIso_barReindex (he : Function.Bijective e.obj) [e.Full] [e.Faithful] [IsIso κ] :
    IsIso (barReindex e f κ) := by
  have : IsIso (sumReindex e f κ) := isIso_familySumReindex e f _ he
  have hterm (M : RightModule k C') (n : ℕ) : IsIso (barReindexTerm e f κ M n) := by
    have := isIso_powerReindex e he M n
    exact inferInstanceAs (IsIso (_ ≫ _))
  have (M : RightModule k C') : IsIso ((barReindex e f κ).app M) := by
    have : ∀ p, IsIso (((barReindex e f κ).app M).f p)
      | Int.negSucc n => hterm M (n + 1)
      | Int.ofNat 0 => hterm M 0
      | Int.ofNat (_ + 1) =>
        ⟨0, (isZero_zero _).eq_of_src _ _,
          ((restrict f).map_isZero (isZero_zero _)).eq_of_src _ _⟩
    exact HomologicalComplex.Hom.isIso_of_components _
  exact NatIso.isIso_of_isIso_app _

end CategoryTheory.Linear.RightModule

end

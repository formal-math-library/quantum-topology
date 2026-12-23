/-
The levels of the bar resolution.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.Flat

/-!
# The levels of the bar resolution

The iterates of the functor `symmInduced` on a module `M` form a semisimplicial module augmented
to `M`.  The sum of the levels carries the alternating sum `levelBoundary` of the faces and the
extra degeneracy `levelRaise`, which is natural for symmetries only, with
`δ h + h δ = 1 - η ε`.

* `symmUnit`, `symmCounit`, `symmMap`: the structure of the comonad.
* `barLevel`, `barFace`: the levels and faces.
* `levelBoundary_levelRaise`: the contraction.
-/

universe u

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory GComplex
open scoped TensorProduct DirectSum Classical

variable {R : Type u} [Field R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]
  (M : LeftModule.{u, u, u, u} R A) {N : LeftModule.{u, u, u, u} R A}

/-- The unit of the induced module at an object. -/
def symmUnit (a : A) : M.obj a →ₗ[R] (symmInduced M).obj a := symmClass M a a (𝟙 a)

/-- A class is the action on a unit. -/
theorem symmClass_eq_act {b a : A} (g : a ⟶ b) (y : M.obj a) :
    symmClass M b a g y = (symmInduced M).act g (symmUnit M a y) := by
  rw [symmUnit, symmInduced_act_class, Category.id_comp]

theorem symmUnit_mem {a : A} {p : ℤ} {y : M.obj a} (hy : y ∈ M.deg a p) :
    symmUnit M a y ∈ (symmInduced M).deg a p :=
  inducedUnit_mem (f := DGSymmetricMonoidalFunctor.id R A) (symmetries R A) M hy

theorem d_symmUnit {a : A} (y : M.obj a) :
    symmUnit M a (M.d a y) = (symmInduced M).d a (symmUnit M a y) :=
  d_inducedUnit (f := DGSymmetricMonoidalFunctor.id R A) (symmetries R A) M y

theorem symmUnit_act {a a' : A} {φ : a ⟶ a'} (hφ : Symm φ) (y : M.obj a) :
    symmUnit M a' (M.act φ y) = (symmInduced M).act φ (symmUnit M a y) := by
  rw [symmUnit, symmUnit, symmInduced_act_class, ← symmClass_rel hφ, Category.id_comp,
    Category.comp_id]

/-- Maps out of the induced module that agree on classes agree. -/
theorem symmInduced_ext {b : A} {T : Type*} [AddCommMonoid T] [Module R T]
    {F G : (symmInduced M).obj b →ₗ[R] T}
    (h : ∀ (a : A) (g : a ⟶ b) (y : M.obj a),
      F (symmClass M b a g y) = G (symmClass M b a g y)) : F = G :=
  LinearMap.ext fun t => symmInduced_induction (P := fun t => F t = G t) (by simp)
    (fun _ _ => h _ _ _) (fun s t hs ht => by simp only [map_add, hs, ht]) t

/-- The counit. -/
def symmCounit : symmInduced M ⟶ M :=
  inducedLift (idSplitting R A) (symmetries R A) M
    { app := fun _ => LinearMap.id
      app_mem := fun h => h
      d_app := fun _ => rfl
      app_act := fun _ _ _ => rfl
      app_μ := fun {a a'} x y => (M.act_id (M.μ a a' (x ⊗ₜ y))).symm }

theorem symmCounit_class {b a : A} (g : a ⟶ b) (y : M.obj a) :
    (symmCounit M).app b (symmClass M b a g y) = M.act g y := by
  unfold symmCounit inducedLift
  exact inducedLiftApp_class (f := DGSymmetricMonoidalFunctor.id R A) (symmetries R A) M _ b a g y

theorem symmCounit_symmUnit {a : A} (y : M.obj a) :
    (symmCounit M).app a (symmUnit M a y) = y := by
  rw [symmUnit, symmCounit_class, M.act_id]

variable {M}

/-- The map of induced modules of a morphism. -/
def symmMap (φ : M ⟶ N) : symmInduced M ⟶ symmInduced N :=
  inducedLift (idSplitting R A) (symmetries R A) M
    { app := fun a => symmUnit N a ∘ₗ φ.app a
      app_mem := fun h => symmUnit_mem N (φ.app_mem h)
      d_app := fun x => (congrArg _ (φ.d_app x)).trans (d_symmUnit N _)
      app_act := fun ψ hψ x =>
        (congrArg _ (φ.app_act ψ x)).trans (symmUnit_act N hψ _)
      app_μ := fun x y => (congrArg _ (φ.app_μ x y)).trans
        (inducedUnit_μ (idSplitting R A) (symmetries R A) N _ _) }

theorem symmMap_class (φ : M ⟶ N) {b a : A} (g : a ⟶ b) (y : M.obj a) :
    (symmMap φ).app b (symmClass M b a g y) = symmClass N b a g (φ.app a y) := by
  unfold symmMap inducedLift
  refine (inducedLiftApp_class (f := DGSymmetricMonoidalFunctor.id R A) (symmetries R A) M _ b a
    g y).trans ?_
  exact (symmClass_eq_act N g _).symm

theorem symmMap_symmUnit (φ : M ⟶ N) {a : A} (y : M.obj a) :
    (symmMap φ).app a (symmUnit M a y) = symmUnit N a (φ.app a y) := by
  rw [symmUnit, symmUnit, symmMap_class]

variable (M)

/-- The iterates of the induced module. -/
def barLevel : ℕ → LeftModule.{u, u, u, u} R A
  | 0 => M
  | n + 1 => symmInduced (barLevel n)

/-- The faces: the counit, applied at each depth. -/
def barFace : ∀ k, Fin (k + 1) → (barLevel M (k + 1) ⟶ barLevel M k)
  | 0 => fun _ => symmCounit M
  | k + 1 => Fin.cases (symmCounit (barLevel M (k + 1))) fun i => symmMap (barFace k i)

theorem barFace_zero (k : ℕ) : barFace M k 0 = symmCounit (barLevel M k) := by
  cases k <;> rfl

theorem barFace_succ (k : ℕ) (i : Fin (k + 1)) :
    barFace M (k + 1) i.succ = symmMap (barFace M k i) :=
  rfl

/-- The counit is natural. -/
theorem symmCounit_symmMap {L L' : LeftModule.{u, u, u, u} R A} (φ : L ⟶ L') {b : A}
    (x : (symmInduced L).obj b) :
    (symmCounit L').app b ((symmMap φ).app b x) = φ.app b ((symmCounit L).app b x) :=
  LinearMap.congr_fun (symmInduced_ext L (F := (symmCounit L').app b ∘ₗ (symmMap φ).app b)
    (G := φ.app b ∘ₗ (symmCounit L).app b) fun a g y => by
      simp only [LinearMap.comp_apply, symmMap_class, symmCounit_class]
      exact (φ.app_act g y).symm) x

/-- Two composites that agree give composites of induced maps that agree. -/
theorem symmMap_symmMap {L L₁ L₂ L' : LeftModule.{u, u, u, u} R A} {φ : L ⟶ L₁} {φ' : L₁ ⟶ L'}
    {ψ : L ⟶ L₂} {ψ' : L₂ ⟶ L'} (h : ∀ a y, φ'.app a (φ.app a y) = ψ'.app a (ψ.app a y))
    {b : A} (x : (symmInduced L).obj b) :
    (symmMap φ').app b ((symmMap φ).app b x) = (symmMap ψ').app b ((symmMap ψ).app b x) :=
  LinearMap.congr_fun (symmInduced_ext L (F := (symmMap φ').app b ∘ₗ (symmMap φ).app b)
    (G := (symmMap ψ').app b ∘ₗ (symmMap ψ).app b) fun a g y => by
      simp only [LinearMap.comp_apply, symmMap_class, h]) x

/-- The semisimplicial identities. -/
theorem barFace_barFace : ∀ (k : ℕ) {i j : Fin (k + 1)}, i ≤ j → ∀ (b : A) x,
    (barFace M k i).app b ((barFace M (k + 1) j.succ).app b x) =
      (barFace M k j).app b ((barFace M (k + 1) i.castSucc).app b x) := by
  intro k
  induction k with
  | zero =>
    intro i j _ b x
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, Fin.castSucc_zero, barFace_succ,
      barFace_zero M 1]
    exact symmCounit_symmMap (barFace M 0 0) x
  | succ k ih =>
    intro i j hij b x
    induction i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, barFace_succ, barFace_zero, barFace_zero]
      exact symmCounit_symmMap (barFace M (k + 1) j) x
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        rw [Fin.castSucc_succ, barFace_succ, barFace_succ, barFace_succ, barFace_succ]
        exact symmMap_symmMap (ih (Fin.succ_le_succ_iff.1 hij)) x

/-- The unit, from one level to the next. -/
def levelUnit (n : ℕ) (b : A) : (barLevel M n).obj b →ₗ[R] (barLevel M (n + 1)).obj b :=
  symmUnit (barLevel M n) b

theorem levelUnit_mem {n : ℕ} {b : A} {p : ℤ} {y : (barLevel M n).obj b}
    (hy : y ∈ (barLevel M n).deg b p) : levelUnit M n b y ∈ (barLevel M (n + 1)).deg b p :=
  symmUnit_mem (barLevel M n) hy

theorem d_levelUnit {n : ℕ} {b : A} (y : (barLevel M n).obj b) :
    levelUnit M n b ((barLevel M n).d b y) = (barLevel M (n + 1)).d b (levelUnit M n b y) :=
  d_symmUnit (barLevel M n) y

theorem levelUnit_act {n : ℕ} {b b' : A} {φ : b ⟶ b'} (hφ : Symm φ) (y : (barLevel M n).obj b) :
    levelUnit M n b' ((barLevel M n).act φ y) =
      (barLevel M (n + 1)).act φ (levelUnit M n b y) :=
  symmUnit_act (barLevel M n) hφ y

/-- The zeroth face undoes the unit. -/
theorem barFace_zero_levelUnit (n : ℕ) {b : A} (y : (barLevel M n).obj b) :
    (barFace M n 0).app b (levelUnit M n b y) = y :=
  (congrArg (fun f : barLevel M (n + 1) ⟶ barLevel M n => f.app b (levelUnit M n b y))
    (barFace_zero M n)).trans (symmCounit_symmUnit _ y)

/-- The later faces commute with the unit. -/
theorem barFace_succ_levelUnit (n : ℕ) (i : Fin (n + 1)) {b : A}
    (y : (barLevel M (n + 1)).obj b) :
    (barFace M (n + 1) i.succ).app b (levelUnit M (n + 1) b y) =
      levelUnit M n b ((barFace M n i).app b y) :=
  symmMap_symmUnit (barFace M n i) y

/-- The levels at one object, as a complex with faces. -/
@[reducible]
def barFaces (b : A) : FaceComplex.{u, u} R where
  obj n := (barLevel M (n + 1)).obj b
  d n := (barLevel M (n + 1)).d b
  face n i := (barFace M (n + 1) i).app b
  d_d n x := (barLevel M (n + 1)).d_d x
  d_face n i x := ((barFace M (n + 1) i).d_app x).symm
  face_face n _ _ h x := barFace_barFace M (n + 1) h b x

/-- The sum of the levels at one object, in the degrees of the levels. -/
def levelSum (b : A) : GComplex.{u, u} R :=
  GComplex.sum fun n : ℕ => GComplex.ofFamily (barLevel M (n + 1)).toComplexFamily b

/-- The inclusion of a level. -/
def levelIn (b : A) (n : ℕ) : (barLevel M (n + 1)).obj b →ₗ[R] (levelSum M b).carrier :=
  DirectSum.lof R ℕ (fun m => (barLevel M (m + 1)).obj b) n

theorem levelIn_mem {b : A} {n : ℕ} {p : ℤ} {x : (barLevel M (n + 1)).obj b}
    (hx : x ∈ (barLevel M (n + 1)).deg b p) : levelIn M b n x ∈ (levelSum M b).deg p :=
  GComplex.lof_mem (fun n : ℕ => GComplex.ofFamily (barLevel M (n + 1)).toComplexFamily b) hx

theorem d_levelIn {b : A} (n : ℕ) (x : (barLevel M (n + 1)).obj b) :
    (levelSum M b).d (levelIn M b n x) = levelIn M b n ((barLevel M (n + 1)).d b x) :=
  DirectSum.lmap_lof (fun m => (barLevel M (m + 1)).d b) n x

/-- Maps out of the sum that agree on each level agree. -/
theorem levelSum_ext {b : A} {T : Type*} [AddCommMonoid T] [Module R T]
    {F G : (levelSum M b).carrier →ₗ[R] T}
    (h : ∀ n x, F (levelIn M b n x) = G (levelIn M b n x)) : F = G :=
  DirectSum.linearMap_ext _ fun n => LinearMap.ext (h n)

/-- A submodule with the elements of degree `p` in each level contains all of degree `p`. -/
theorem levelSum_deg_le {b : A} {p : ℤ} {S : Submodule R (levelSum M b).carrier}
    (h : ∀ n, ∀ x ∈ (barLevel M (n + 1)).deg b p, levelIn M b n x ∈ S) :
    (levelSum M b).deg p ≤ S :=
  iSup_le fun n => Submodule.map_le_iff_le_comap.2 (h n)

/-- The map out of the sum with given values on the levels. -/
def levelDesc {b : A} {T : Type u} [AddCommGroup T] [Module R T]
    (F : ∀ n, (barLevel M (n + 1)).obj b →ₗ[R] T) : (levelSum M b).carrier →ₗ[R] T :=
  DirectSum.toModule R ℕ T (M := fun m => (barLevel M (m + 1)).obj b) F

@[simp]
theorem levelDesc_levelIn {b : A} {T : Type u} [AddCommGroup T] [Module R T]
    (F : ∀ n, (barLevel M (n + 1)).obj b →ₗ[R] T) (n : ℕ) (x : (barLevel M (n + 1)).obj b) :
    levelDesc M F (levelIn M b n x) = F n x :=
  DirectSum.toModule_lof R (M := fun m => (barLevel M (m + 1)).obj b) n x

/-- The action, level by level. -/
def levelAct (b b' : A) :
    (b ⟶ b') →ₗ[R] (levelSum M b).carrier →ₗ[R] (levelSum M b').carrier :=
  LinearMap.flip (levelDesc M (T := (b ⟶ b') →ₗ[R] (levelSum M b').carrier) fun n =>
    LinearMap.llcomp R (b ⟶ b') ((barLevel M (n + 1)).obj b') (levelSum M b').carrier
      (levelIn M b' n) ∘ₗ (barLevel M (n + 1)).act.flip)

@[simp]
theorem levelAct_levelIn {b b' : A} (ψ : b ⟶ b') (n : ℕ) (x : (barLevel M (n + 1)).obj b) :
    levelAct M b b' ψ (levelIn M b n x) = levelIn M b' n ((barLevel M (n + 1)).act ψ x) := by
  rw [levelAct, LinearMap.flip_apply, levelDesc_levelIn]
  rfl

theorem levelAct_mem {b b' : A} {p q : ℤ} {ψ : b ⟶ b'} {t : (levelSum M b).carrier}
    (hψ : ψ ∈ homDeg b b' p) (ht : t ∈ (levelSum M b).deg q) :
    levelAct M b b' ψ t ∈ (levelSum M b').deg (q + p) :=
  levelSum_deg_le M (S := ((levelSum M b').deg (q + p)).comap (levelAct M b b' ψ))
    (fun n x hx => by
      rw [Submodule.mem_comap, levelAct_levelIn]
      exact levelIn_mem M ((barLevel M (n + 1)).act_mem hψ hx)) ht

theorem d_levelAct {b b' : A} {p : ℤ} {ψ : b ⟶ b'} (hψ : ψ ∈ homDeg b b' p)
    (t : (levelSum M b).carrier) :
    (levelSum M b').d (levelAct M b b' ψ t) = levelAct M b b' (ChainDGCategory.d b b' ψ) t +
      koszul R p • levelAct M b b' ψ ((levelSum M b).d t) := by
  refine LinearMap.congr_fun (levelSum_ext M (F := (levelSum M b').d ∘ₗ levelAct M b b' ψ)
    (G := levelAct M b b' (ChainDGCategory.d b b' ψ) +
      koszul R p • (levelAct M b b' ψ ∘ₗ (levelSum M b).d)) fun n x => ?_) t
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, levelAct_levelIn,
    d_levelIn]
  rw [(barLevel M (n + 1)).d_act x hψ, negOnePow_smul (R := R), map_add, map_smul]

theorem levelAct_id {b : A} (t : (levelSum M b).carrier) : levelAct M b b (𝟙 b) t = t :=
  LinearMap.congr_fun (levelSum_ext M (F := levelAct M b b (𝟙 b)) (G := LinearMap.id)
    fun n x => by simp [(barLevel M (n + 1)).act_id]) t

theorem levelAct_comp {b b' b'' : A} (ψ : b ⟶ b') (ψ' : b' ⟶ b'') (t : (levelSum M b).carrier) :
    levelAct M b b'' (ψ ≫ ψ') t = levelAct M b' b'' ψ' (levelAct M b b' ψ t) :=
  LinearMap.congr_fun (levelSum_ext M (F := levelAct M b b'' (ψ ≫ ψ'))
    (G := levelAct M b' b'' ψ' ∘ₗ levelAct M b b' ψ)
    fun n x => by simp [(barLevel M (n + 1)).act_comp]) t

/-- The alternating sum of the faces out of one level. -/
def levelBoundaryAt (b : A) : ∀ n, (barLevel M (n + 1)).obj b →ₗ[R] (levelSum M b).carrier
  | 0 => 0
  | n + 1 => levelIn M b n ∘ₗ
      ∑ i : Fin (n + 2), FaceComplex.sign R (i : ℕ) • (barFace M (n + 1) i).app b

/-- The alternating sum of the faces. -/
def levelBoundary (b : A) : (levelSum M b).carrier →ₗ[R] (levelSum M b).carrier :=
  levelDesc M (levelBoundaryAt M b)

theorem levelBoundary_zero {b : A} (x : (barLevel M 1).obj b) :
    levelBoundary M b (levelIn M b 0 x) = 0 := by
  rw [levelBoundary, levelDesc_levelIn, levelBoundaryAt, LinearMap.zero_apply]

theorem levelBoundary_succ {b : A} (n : ℕ) (x : (barLevel M (n + 2)).obj b) :
    levelBoundary M b (levelIn M b (n + 1) x) = levelIn M b n
      (∑ i : Fin (n + 2), FaceComplex.sign R (i : ℕ) • (barFace M (n + 1) i).app b x) := by
  rw [levelBoundary, levelDesc_levelIn, levelBoundaryAt]
  simp only [LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]

theorem levelBoundary_levelBoundary {b : A} (t : (levelSum M b).carrier) :
    levelBoundary M b (levelBoundary M b t) = 0 := by
  refine LinearMap.congr_fun (levelSum_ext M (F := levelBoundary M b ∘ₗ levelBoundary M b)
    (G := 0) fun n x => ?_) t
  rcases n with _ | _ | n
  · simp [levelBoundary_zero]
  · simp [levelBoundary_succ, levelBoundary_zero]
  · rw [LinearMap.comp_apply, levelBoundary_succ, levelBoundary_succ]
    exact (congrArg _ ((barFaces M b).sum_face_face n x)).trans (map_zero _)

theorem levelBoundary_act {b b' : A} (ψ : b ⟶ b') (t : (levelSum M b).carrier) :
    levelBoundary M b' (levelAct M b b' ψ t) = levelAct M b b' ψ (levelBoundary M b t) := by
  refine LinearMap.congr_fun (levelSum_ext M (F := levelBoundary M b' ∘ₗ levelAct M b b' ψ)
    (G := levelAct M b b' ψ ∘ₗ levelBoundary M b) fun n x => ?_) t
  rcases n with _ | n
  · simp [levelBoundary_zero]
  · simp only [LinearMap.comp_apply, levelAct_levelIn, levelBoundary_succ, map_sum, map_smul,
      (barFace M (n + 1) _).app_act]

theorem levelBoundary_mem {b : A} {p : ℤ} {t : (levelSum M b).carrier}
    (ht : t ∈ (levelSum M b).deg p) : levelBoundary M b t ∈ (levelSum M b).deg p :=
  levelSum_deg_le M (S := ((levelSum M b).deg p).comap (levelBoundary M b)) (fun n x hx => by
    rw [Submodule.mem_comap]
    rcases n with _ | n
    · rw [levelBoundary_zero]; exact zero_mem _
    · rw [levelBoundary_succ]
      exact levelIn_mem M (sum_mem fun i _ => Submodule.smul_mem _ _
        ((barFace M (n + 1) i).app_mem hx))) ht

/-- The extra degeneracy. -/
def levelRaise (b : A) : (levelSum M b).carrier →ₗ[R] (levelSum M b).carrier :=
  levelDesc M fun n => levelIn M b (n + 1) ∘ₗ levelUnit M (n + 1) b

theorem levelRaise_levelIn {b : A} (n : ℕ) (x : (barLevel M (n + 1)).obj b) :
    levelRaise M b (levelIn M b n x) =
      levelIn M b (n + 1) (levelUnit M (n + 1) b x) :=
  levelDesc_levelIn M _ n x

theorem levelRaise_act {b b' : A} {ψ : b ⟶ b'} (hψ : Symm ψ) (t : (levelSum M b).carrier) :
    levelRaise M b' (levelAct M b b' ψ t) = levelAct M b b' ψ (levelRaise M b t) :=
  LinearMap.congr_fun (levelSum_ext M (F := levelRaise M b' ∘ₗ levelAct M b b' ψ)
    (G := levelAct M b b' ψ ∘ₗ levelRaise M b) fun n x => by
      simp only [LinearMap.comp_apply, levelAct_levelIn, levelRaise_levelIn]
      rw [levelUnit_act M hψ]) t

theorem levelRaise_d {b : A} (t : (levelSum M b).carrier) :
    levelRaise M b ((levelSum M b).d t) = (levelSum M b).d (levelRaise M b t) :=
  LinearMap.congr_fun (levelSum_ext M (F := levelRaise M b ∘ₗ (levelSum M b).d)
    (G := (levelSum M b).d ∘ₗ levelRaise M b) fun n x => by
      simp only [LinearMap.comp_apply, d_levelIn, levelRaise_levelIn]
      rw [d_levelUnit]) t

theorem levelRaise_mem {b : A} {p : ℤ} {t : (levelSum M b).carrier}
    (ht : t ∈ (levelSum M b).deg p) : levelRaise M b t ∈ (levelSum M b).deg p :=
  levelSum_deg_le M (S := ((levelSum M b).deg p).comap (levelRaise M b)) (fun n x hx => by
    rw [Submodule.mem_comap, levelRaise_levelIn]
    exact levelIn_mem M (levelUnit_mem M hx)) ht

/-- The inclusion of `M` in the lowest level. -/
def levelBase (b : A) : M.obj b →ₗ[R] (levelSum M b).carrier :=
  levelIn M b 0 ∘ₗ levelUnit M 0 b

theorem levelBase_apply {b : A} (x : M.obj b) :
    levelBase M b x = levelIn M b 0 (levelUnit M 0 b x) :=
  rfl

theorem levelBase_act {b b' : A} {ψ : b ⟶ b'} (hψ : Symm ψ) (x : M.obj b) :
    levelBase M b' (M.act ψ x) = levelAct M b b' ψ (levelBase M b x) := by
  rw [levelBase_apply, levelBase_apply, levelAct_levelIn]
  exact congrArg _ (levelUnit_act M (n := 0) hψ x)

theorem levelBase_d {b : A} (x : M.obj b) :
    levelBase M b (M.d b x) = (levelSum M b).d (levelBase M b x) := by
  rw [levelBase_apply, levelBase_apply, d_levelIn]
  exact congrArg _ (d_levelUnit M (n := 0) x)

theorem levelBase_mem {b : A} {p : ℤ} {x : M.obj b} (hx : x ∈ M.deg b p) :
    levelBase M b x ∈ (levelSum M b).deg p :=
  levelIn_mem M (levelUnit_mem M (n := 0) hx)

/-- The augmentation out of one level. -/
def levelAugmentAt (b : A) : ∀ n, (barLevel M (n + 1)).obj b →ₗ[R] M.obj b
  | 0 => (barFace M 0 0).app b
  | _ + 1 => 0

/-- The augmentation to `M`. -/
def levelAugment (b : A) : (levelSum M b).carrier →ₗ[R] M.obj b :=
  levelDesc M (levelAugmentAt M b)

theorem levelAugment_zero {b : A} (x : (barLevel M 1).obj b) :
    levelAugment M b (levelIn M b 0 x) = (barFace M 0 0).app b x :=
  levelDesc_levelIn M (levelAugmentAt M b) 0 x

theorem levelAugment_succ {b : A} (n : ℕ) (x : (barLevel M (n + 2)).obj b) :
    levelAugment M b (levelIn M b (n + 1) x) = 0 :=
  levelDesc_levelIn M (levelAugmentAt M b) (n + 1) x

theorem levelAugment_act {b b' : A} (ψ : b ⟶ b') (t : (levelSum M b).carrier) :
    levelAugment M b' (levelAct M b b' ψ t) = M.act ψ (levelAugment M b t) := by
  refine LinearMap.congr_fun (levelSum_ext M (F := levelAugment M b' ∘ₗ levelAct M b b' ψ)
    (G := M.act ψ ∘ₗ levelAugment M b) fun n x => ?_) t
  rcases n with _ | n
  · simp only [LinearMap.comp_apply, levelAct_levelIn, levelAugment_zero]
    exact (barFace M 0 0).app_act ψ x
  · simp only [LinearMap.comp_apply, levelAct_levelIn, levelAugment_succ, map_zero]

theorem levelAugment_levelRaise {b : A} (t : (levelSum M b).carrier) :
    levelAugment M b (levelRaise M b t) = 0 :=
  LinearMap.congr_fun (levelSum_ext M (F := levelAugment M b ∘ₗ levelRaise M b) (G := 0)
    fun n x => by simp [levelRaise_levelIn, levelAugment_succ]) t

theorem levelAugment_levelBase {b : A} (x : M.obj b) :
    levelAugment M b (levelBase M b x) = x := by
  rw [levelBase_apply, levelAugment_zero]
  exact barFace_zero_levelUnit M 0 x

theorem levelAugment_levelBoundary {b : A} (t : (levelSum M b).carrier) :
    levelAugment M b (levelBoundary M b t) = 0 := by
  refine LinearMap.congr_fun (levelSum_ext M (F := levelAugment M b ∘ₗ levelBoundary M b) (G := 0)
    fun n x => ?_) t
  rcases n with _ | _ | n
  · simp [levelBoundary_zero]
  · rw [LinearMap.comp_apply, levelBoundary_succ, levelAugment_zero, Fin.sum_univ_two, map_add,
      map_smul, map_smul, LinearMap.zero_apply]
    have h := barFace_barFace M 0 (i := 0) (j := 0) le_rfl b x
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero] at h
    simp [FaceComplex.sign, h]
    rfl
  · simp [levelBoundary_succ, levelAugment_succ]

/-- **The contraction.** -/
theorem levelBoundary_levelRaise {b : A} (t : (levelSum M b).carrier) :
    levelBoundary M b (levelRaise M b t) = t - levelRaise M b (levelBoundary M b t) -
      levelBase M b (levelAugment M b t) := by
  refine LinearMap.congr_fun (levelSum_ext M (F := levelBoundary M b ∘ₗ levelRaise M b)
    (G := LinearMap.id - levelRaise M b ∘ₗ levelBoundary M b -
      levelBase M b ∘ₗ levelAugment M b) fun n x => ?_) t
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, levelRaise_levelIn,
    levelBoundary_succ]
  rw [Fin.sum_univ_succ, barFace_zero_levelUnit]
  simp only [barFace_succ_levelUnit]
  rcases n with _ | n
  · simp [levelBoundary_zero, levelAugment_zero, FaceComplex.sign, sub_eq_add_neg]
    rfl
  · rw [levelBoundary_succ, levelRaise_levelIn, levelAugment_succ, map_zero, sub_zero]
    simp [FaceComplex.sign, pow_succ, map_sum, sub_eq_add_neg]

end ChainFactorization.DerivedExtension

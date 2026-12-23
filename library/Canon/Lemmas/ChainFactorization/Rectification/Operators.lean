/-
Operators on the paths of an A∞ category.
-/
import Canon.Lemmas.ChainFactorization.HochschildInvariance.Blocks

/-!
# Operators on the paths of an A∞ category

The paths that end in an object `X` are the bar resolution of the module which `X` represents.  An
operator from `X` to `Y` gives a morphism to `Y` for each path that ends in `X`, linearly in each
arrow.  Operators compose, and the operations of the category give a differential.

* `ChainFactorization.operators`: the operators of one degree.
* `ChainFactorization.pull`, `ChainFactorization.opComp`: an operator acts on the functions of
  paths, and operators compose.
* `ChainFactorization.muSum`, `ChainFactorization.opDiff`: the differential of the functions of
  paths, and of operators.
* `ChainFactorization.opComp_assoc`, `ChainFactorization.opDiff_opDiff` and
  `ChainFactorization.opDiff_opComp`: the operators form a differential graded category.
-/

universe w u

open CategoryTheory GradedLinearQuiver Quiver

namespace ChainFactorization

noncomputable section

variable {K : Type w} [CommRing K] {Q : GradedLinearQuiver.{w, u} K} {M : Type*} [AddCommGroup M]
  [Module K M]

/-- A linear function of the morphisms, from linear functions of those of each degree. -/
def homLift {X Y : Q.Obj} (f : ∀ n, Q.homDeg X Y n →ₗ[K] M) : Q.Hom X Y →ₗ[K] M :=
  DirectSum.toModule K ℤ M f ∘ₗ (LinearEquiv.ofBijective (DirectSum.coeLinearMap (Q.homDeg X Y))
    (Q.isInternal X Y)).symm.toLinearMap

theorem homLift_apply {X Y : Q.Obj} (f : ∀ n, Q.homDeg X Y n →ₗ[K] M) {n : ℤ}
    (a : Q.homDeg X Y n) : homLift f (a : Q.Hom X Y) = f n a := by
  refine Eq.trans (congrArg (DirectSum.toModule K ℤ M f) ((LinearEquiv.symm_apply_eq _).2
    (DirectSum.coeLinearMap_lof (R := K) (Q.homDeg X Y) n a).symm)) ?_
  rw [DirectSum.toModule_lof]

namespace IsArrowLinear

variable {X Y Z W : Q.Obj} {g : Path X W → M} (hg : IsArrowLinear g) (p : Path X Y) (s : Path Z W)
include hg

theorem map_add (n : ℤ) (a b : Q.homDeg Y Z n) : g ((p.cons ⟨n, a + b⟩).comp s) =
    g ((p.cons ⟨n, a⟩).comp s) + g ((p.cons ⟨n, b⟩).comp s) := by
  simpa only [one_smul] using hg.map_combination p 1 a b s

theorem map_smul (n : ℤ) (c : K) (a : Q.homDeg Y Z n) :
    g ((p.cons ⟨n, c • a⟩).comp s) = c • g ((p.cons ⟨n, a⟩).comp s) := by
  simpa only [add_zero, hg.eq_zero p (⟨n, 0⟩ : Y ⟶ Z) rfl s] using hg.map_combination p c a 0 s

/-- A function that is linear in each arrow, as a linear function of one of them. -/
def insert : Q.Hom Y Z →ₗ[K] M :=
  homLift fun n =>
    { toFun a := g ((p.cons ⟨n, a⟩).comp s)
      map_add' := hg.map_add p s n
      map_smul' := hg.map_smul p s n }

theorem insert_apply (e : Y ⟶ Z) : hg.insert p s (e.2 : Q.Hom Y Z) = g ((p.cons e).comp s) :=
  homLift_apply _ e.2

end IsArrowLinear

theorem IsArrowLinear.comp_right {X Y W : Q.Obj} {g : Path X W → M} (hg : IsArrowLinear g)
    (q : Path Y W) : IsArrowLinear fun t : Path X Y => g (t.comp q) := fun _ _ _ p c a b s => by
  beta_reduce
  simp only [Path.comp_assoc]
  exact hg.map_combination p c a b (s.comp q)

theorem IsArrowLinear.sub {X Y : Q.Obj} {g h : Path X Y → M} (hg : IsArrowLinear g)
    (hh : IsArrowLinear h) : IsArrowLinear fun t => g t - h t := by
  simpa only [sub_eq_add_neg, neg_one_zsmul] using hg.add (isArrowLinear_const_smul hh (-1))

theorem IsArrowLinear.comp_left {X Y W : Q.Obj} {g : Path X W → M} (hg : IsArrowLinear g)
    (q : Path X Y) : IsArrowLinear fun t : Path Y W => g (q.comp t) := fun _ _ _ p c a b s => by
  beta_reduce
  simp only [← Path.comp_assoc, Path.comp_cons]
  exact hg.map_combination (q.comp p) c a b s

variable (Q) in
/-- The operators from `X` to `Y` of degree `m`: functions of the paths that end in `X` with values
in the morphisms to `Y`, linear in each arrow and of degree `m` for the suspended degrees. -/
def operators (X Y : Q.Obj) (m : ℤ) : Submodule K (∀ Z : Q.Obj, Path Z X → Q.Hom Z Y) where
  carrier := {φ | ∀ Z, IsArrowLinear (φ Z) ∧
    ∀ t : Path Z X, φ Z t ∈ Q.homDeg Z Y (shiftedSign t + m + 1)}
  add_mem' hφ hψ Z := ⟨(hφ Z).1.add (hψ Z).1, fun t => add_mem ((hφ Z).2 t) ((hψ Z).2 t)⟩
  zero_mem' _ := ⟨isArrowLinear_zero, fun _ => zero_mem _⟩
  smul_mem' c _ hφ Z := ⟨(hφ Z).1.map (c • LinearMap.id), fun t =>
    Submodule.smul_mem _ c ((hφ Z).2 t)⟩

variable {X Y Z W : Q.Obj} {l m n : ℤ}

/-- The value of an operator, as an arrow. -/
abbrev opArrow (φ : operators Q X Y m) (t : Path Z X) : Z ⟶ Y :=
  ⟨shiftedSign t + m + 1, φ.1 Z t, (φ.2 Z).2 t⟩

theorem shiftedSign_opArrow (φ : operators Q X Y m) (u : Path W Z) (v : Path Z X) :
    shiftedSign (u.cons (opArrow φ v)) = shiftedSign u + shiftedSign v + m := by
  simp only [shiftedSign, pathDeg, Path.length_cons, Nat.cast_add, Nat.cast_one]
  ring

/-- An operator acts on the functions of paths: it is applied to the ends of a path. -/
def pull (φ : operators Q X Y m) : (Path Z Y → M) →ₗ[K] Path Z X → M where
  toFun g t := splitSum t fun _ u v =>
    ((m * shiftedSign u).negOnePow : ℤ) • g (u.cons (opArrow φ v))
  map_add' g h := funext fun t => by simp only [Pi.add_apply, smul_add, splitSum_add]
  map_smul' c g := funext fun t => by
    simp only [Pi.smul_apply, smul_comm _ c, splitSum_smul, RingHom.id_apply]

theorem pull_apply (φ : operators Q X Y m) (g : Path Z Y → M) (t : Path Z X) : pull φ g t =
    splitSum t fun _ u v => ((m * shiftedSign u).negOnePow : ℤ) • g (u.cons (opArrow φ v)) := rfl

theorem insert_opArrow (φ : operators Q X Y m) {g : Path Z Y → M} (hg : IsArrowLinear g)
    (u : Path Z W) (v : Path W X) : hg.insert u .nil (φ.1 W v) = g (u.cons (opArrow φ v)) :=
  hg.insert_apply u .nil (opArrow φ v)

theorem isArrowLinear_pull (φ : operators Q X Y m) {g : Path Z Y → M} (hg : IsArrowLinear g) :
    IsArrowLinear (pull φ g) := by
  rw [funext (pull_apply φ g)]
  refine isArrowLinear_splitSum (fun U v => ?_) fun U u => isArrowLinear_const_smul ?_ _
  · exact (hg.comp_right (Path.nil.cons (opArrow φ v))).signSmul fun i => (m * i).negOnePow
  · simp only [← insert_opArrow φ hg]
    exact (φ.2 U).1.map (hg.insert u .nil)

theorem pull_mem (φ : operators Q X Y m) {g : Path W Y → Q.Hom W Z}
    (hg : ∀ t, g t ∈ Q.homDeg W Z (shiftedSign t + n + 1)) (t : Path W X) :
    pull φ g t ∈ Q.homDeg W Z (shiftedSign t + (m + n) + 1) := by
  rw [pull_apply]
  refine splitSum_mem _ t fun U u v huv => zsmul_mem ?_ _
  have h := hg (u.cons (opArrow φ v))
  rwa [shiftedSign_opArrow, ← shiftedSign_comp, huv, add_assoc (shiftedSign t)] at h

theorem pull_add (φ φ' : operators Q X Y m) {g : Path W Y → M} (hg : IsArrowLinear g)
    (t : Path W X) : pull (φ + φ') g t = pull φ g t + pull φ' g t := by
  rw [pull_apply, pull_apply, pull_apply, ← splitSum_add]
  refine splitSum_congr t fun U u v => ?_
  rw [← smul_add, ← insert_opArrow _ hg, ← insert_opArrow _ hg, ← insert_opArrow _ hg]
  exact congrArg _ ((hg.insert u .nil).map_add (φ.1 U v) (φ'.1 U v))

theorem pull_smul (c : K) (φ : operators Q X Y m) {g : Path W Y → M} (hg : IsArrowLinear g)
    (t : Path W X) : pull (c • φ) g t = c • pull φ g t := by
  rw [pull_apply, pull_apply, ← splitSum_smul]
  refine splitSum_congr t fun U u v => ?_
  rw [smul_comm c, ← insert_opArrow _ hg, ← insert_opArrow _ hg]
  exact congrArg _ ((hg.insert u .nil).map_smul c (φ.1 U v))

/-- **Operators compose.** -/
def opComp : operators Q X Y m →ₗ[K] operators Q Y Z n →ₗ[K] operators Q X Z (m + n) :=
  LinearMap.mk₂ K (fun φ ψ => ⟨fun W => pull φ (ψ.1 W), fun W =>
    ⟨isArrowLinear_pull φ (ψ.2 W).1, pull_mem φ (ψ.2 W).2⟩⟩)
    (fun φ φ' ψ => Subtype.ext (funext fun W => funext fun t => pull_add φ φ' (ψ.2 W).1 t))
    (fun c φ ψ => Subtype.ext (funext fun W => funext fun t => pull_smul c φ (ψ.2 W).1 t))
    (fun φ ψ ψ' => Subtype.ext (funext fun W => (pull φ).map_add (ψ.1 W) (ψ'.1 W)))
    fun c φ ψ => Subtype.ext (funext fun W => (pull φ).map_smul c (ψ.1 W))

omit [Module K M] in
theorem splitSum_zsmul {M : Type*} [AddCommGroup M] (k : ℤ) (t : Path X Y)
    (F : ∀ U, Path X U → Path U Y → M) :
    k • splitSum t F = splitSum t fun U a b => k • F U a b :=
  splitSum_map (zsmulAddGroupHom k) t F

theorem pull_pull (φ : operators Q X Y m) (ψ : operators Q Y Z n) (hψ : ψ.1 Y .nil = 0)
    {g : Path W Z → M} (hg : IsArrowLinear g) (t : Path W X) :
    pull φ (pull ψ g) t = pull (opComp φ ψ) g t := by
  have h1 : ∀ U (u : Path W U) (v : Path U X), ((m * shiftedSign u).negOnePow : ℤ) •
      pull ψ g (u.cons (opArrow φ v)) = splitSum u fun _ a b =>
        (((m + n) * shiftedSign a).negOnePow : ℤ) • ((m * shiftedSign b).negOnePow : ℤ) •
          g (a.cons (opArrow ψ (b.cons (opArrow φ v)))) := fun U u v => by
    rw [pull_apply, splitSum_cons_last, ← insert_opArrow ψ hg (u.cons (opArrow φ v)), hψ, map_zero,
      smul_zero, add_zero, splitSum_zsmul]
    refine splitSum_congr_mem u fun U' a b hab => ?_
    rw [negOnePow_smul_smul, negOnePow_smul_smul, ← hab, shiftedSign_comp]
    ring_nf
  rw [pull_apply, splitSum_congr t h1, splitSum_assoc t fun _ _ a b v => _, pull_apply]
  refine splitSum_congr t fun U a r => ?_
  rw [← insert_opArrow (opComp φ ψ) hg]
  rw [show (opComp φ ψ).1 U r = pull φ (ψ.1 U) r from rfl, pull_apply,
    ← LinearMap.toAddMonoidHom_coe, splitSum_map, splitSum_zsmul]
  refine splitSum_congr r fun V b v => ?_
  rw [← insert_opArrow ψ hg]
  exact congrArg _ (map_zsmul _ _ _).symm

variable (A : AInfinityCategory Q)

/-- The differential of functions of paths: the operations are applied to the parts of a path. -/
def muSum : (Path X Y → M) →ₗ[K] Path X Y → M where
  toFun g t := splitSum t fun _ a r => splitSum r fun _ b c =>
    ((shiftedSign a).negOnePow : ℤ) • g ((a.cons (muArrow A b)).comp c)
  map_add' g h := funext fun t => by simp only [Pi.add_apply, smul_add, splitSum_add]
  map_smul' c g := funext fun t => by
    simp only [Pi.smul_apply, smul_comm _ c, splitSum_smul, RingHom.id_apply]

theorem muSum_apply (g : Path X Y → M) (t : Path X Y) : muSum A g t =
    splitSum t fun _ a r => splitSum r fun _ b c =>
      ((shiftedSign a).negOnePow : ℤ) • g ((a.cons (muArrow A b)).comp c) := rfl

/-- The differential at a path with a marked arrow. -/
theorem muSum_cons_comp {g : Path X Y → M} (p : Path X Z) (e : Z ⟶ W) (s : Path W Y) :
    muSum A g ((p.cons e).comp s) =
      (splitSum p fun _ a r => splitSum r fun _ b c =>
        ((shiftedSign a).negOnePow : ℤ) • g ((a.cons (muArrow A b)).comp ((c.cons e).comp s))) +
      (splitSum p fun _ a b => splitSum s fun _ c d => ((shiftedSign a).negOnePow : ℤ) •
        g ((a.cons (muArrow A ((b.cons e).comp c))).comp d)) +
      splitSum s fun _ a r => splitSum r fun _ b c =>
        ((shiftedSign ((p.cons e).comp a)).negOnePow : ℤ) •
          g ((((p.cons e).comp a).cons (muArrow A b)).comp c) := by
  rw [muSum_apply, splitSum_cons_comp]
  simp only [splitSum_cons_comp, splitSum_add]

/-- **The differential of functions of paths has square zero.** -/
theorem muSum_muSum {g : Path X Y → M} (hg : IsArrowLinear g) (t : Path X Y) :
    muSum A (muSum A g) t = 0 := by
  have h1 : ∀ B C D E (a : Path X B) (b : Path B C) (c : Path C D) (d : Path D E) (e : Path E Y),
      ((shiftedSign (a.comp (b.comp c))).negOnePow : ℤ) • ((shiftedSign a).negOnePow : ℤ) •
          g ((a.cons (muArrow A b)).comp ((c.cons (muArrow A d)).comp e)) +
        ((shiftedSign a).negOnePow : ℤ) •
          ((shiftedSign ((a.cons (muArrow A b)).comp c)).negOnePow : ℤ) •
            g ((((a.cons (muArrow A b)).comp c).cons (muArrow A d)).comp e) = 0 := by
    intro B C D E a b c d e
    rw [negOnePow_smul_smul, negOnePow_smul_smul, shiftedSign_comp (a.cons _), shiftedSign_muArrow,
      shiftedSign_comp, shiftedSign_comp,
      show shiftedSign a + (shiftedSign a + shiftedSign b + 1 + shiftedSign c) =
        shiftedSign a + (shiftedSign b + shiftedSign c) + shiftedSign a + 1 by ring,
      negOnePow_succ, neg_smul, ← sub_eq_add_neg, sub_eq_zero]
    exact congrArg _ (congrArg g (by rw [← Path.comp_assoc, Path.comp_cons]))
  have h2 : ∀ B C (a : Path X B) (q : Path B C) (d : Path C Y),
      (splitSum q fun _ b r => splitSum r fun _ v c =>
        ((shiftedSign (a.comp b)).negOnePow : ℤ) • ((shiftedSign a).negOnePow : ℤ) •
          g ((a.cons (muArrow A ((b.cons (muArrow A v)).comp c))).comp d)) = 0 := by
    intro B C a q d
    refine Eq.trans ?_ ((congrArg (hg.insert a d) (relation_splitSum A q)).trans (map_zero _))
    rw [← LinearMap.toAddMonoidHom_coe, splitSum_map]
    refine splitSum_congr q fun _ b r => ?_
    rw [splitSum_map]
    refine splitSum_congr r fun _ v c => ?_
    rw [map_zsmul, negOnePow_smul_smul, shiftedSign_comp,
      negOnePow_eq_of_even (j := shiftedSign b) ⟨shiftedSign a, by ring⟩]
    exact congrArg _ (hg.insert_apply a d (muArrow A _)).symm
  have h3 : muSum A (muSum A g) t =
      (splitSum t fun _ u r => splitSum r fun _ v x => splitSum u fun _ a r' =>
        splitSum r' fun _ b c => ((shiftedSign (a.comp (b.comp c))).negOnePow : ℤ) •
          ((shiftedSign a).negOnePow : ℤ) •
            g ((a.cons (muArrow A b)).comp ((c.cons (muArrow A v)).comp x))) +
      (splitSum t fun _ u r => splitSum r fun _ v x => splitSum u fun _ a b =>
        splitSum x fun _ c d => ((shiftedSign (a.comp b)).negOnePow : ℤ) •
          ((shiftedSign a).negOnePow : ℤ) •
            g ((a.cons (muArrow A ((b.cons (muArrow A v)).comp c))).comp d)) +
      splitSum t fun _ a r => splitSum r fun _ b r' => splitSum r' fun _ c r'' =>
        splitSum r'' fun _ d e => ((shiftedSign a).negOnePow : ℤ) •
          ((shiftedSign ((a.cons (muArrow A b)).comp c)).negOnePow : ℤ) •
            g ((((a.cons (muArrow A b)).comp c).cons (muArrow A d)).comp e) := by
    rw [muSum_apply, ← splitSum_add, ← splitSum_add]
    refine splitSum_congr t fun U u r => ?_
    rw [← splitSum_add, ← splitSum_add]
    refine splitSum_congr r fun V v x => ?_
    rw [muSum_cons_comp, smul_add, smul_add]
    simp only [splitSum_zsmul]
    refine congrArg₂ _ (congrArg₂ _ ?_ ?_) rfl
    · refine splitSum_congr_mem u fun _ a r' h => splitSum_congr_mem r' fun _ b c h' => ?_
      rw [h', h]
    · refine splitSum_congr_mem u fun _ a b h => ?_
      rw [h]
  rw [h3, splitSum_reshape_left t, splitSum_reshape_middle t, add_right_comm]
  simp only [← splitSum_add, h1, h2, splitSum_zero, add_zero]

theorem isArrowLinear_muSum {g : Path X Y → M} (hg : IsArrowLinear g) :
    IsArrowLinear (muSum A g) := by
  rw [funext (muSum_apply A g)]
  refine isArrowLinear_splitSum (fun U r => isArrowLinear_splitSum_const r fun V b c => ?_)
    fun U a => isArrowLinear_splitSum (fun V c => ?_) fun V b => ?_
  · simpa only [← cons_comp] using
      (hg.comp_right ((Path.nil.cons (muArrow A b)).comp c)).signSmul fun i => i.negOnePow
  · simp only [← hg.insert_apply a c (muArrow A _)]
    exact isArrowLinear_const_smul ((isArrowLinear_mu A).map (hg.insert a c)) _
  · exact isArrowLinear_const_smul (hg.comp_left (a.cons (muArrow A b))) _

theorem muSum_mem {g : Path X Y → Q.Hom X Z}
    (hg : ∀ t, g t ∈ Q.homDeg X Z (shiftedSign t + m + 1)) (t : Path X Y) :
    muSum A g t ∈ Q.homDeg X Z (shiftedSign t + (m + 1) + 1) := by
  rw [muSum_apply]
  refine splitSum_mem _ t fun U a r har => splitSum_mem _ r fun V b c hbc => zsmul_mem ?_ _
  have h := hg ((a.cons (muArrow A b)).comp c)
  rw [shiftedSign_comp, shiftedSign_muArrow] at h
  rw [← har, ← hbc, shiftedSign_comp, shiftedSign_comp]
  convert h using 2
  ring

theorem mu_mem (t : Path X Y) : A.μ t ∈ Q.homDeg X Y (shiftedSign t + 1 + 1) := by
  have h := A.μ_mem t
  rwa [show pathDeg t + 2 - t.length = shiftedSign t + 1 + 1 by rw [shiftedSign]; ring] at h

/-- **The differential of an operator** is its commutator with the operations. -/
def opDiff : operators Q X Y m →ₗ[K] operators Q X Y (m + 1) where
  toFun φ := ⟨fun Z => pull φ A.μ - (m.negOnePow : ℤ) • muSum A (φ.1 Z), fun Z =>
    ⟨(isArrowLinear_pull φ (isArrowLinear_mu A)).sub
      (isArrowLinear_const_smul (isArrowLinear_muSum A (φ.2 Z).1) _), fun t =>
        sub_mem (pull_mem φ (mu_mem A) t) (zsmul_mem (muSum_mem A (φ.2 Z).2 t) _)⟩⟩
  map_add' φ ψ := Subtype.ext (funext fun Z => funext fun t => by
    change pull (φ + ψ) A.μ t - (m.negOnePow : ℤ) • muSum A (φ.1 Z + ψ.1 Z) t =
      pull φ A.μ t - (m.negOnePow : ℤ) • muSum A (φ.1 Z) t +
        (pull ψ A.μ t - (m.negOnePow : ℤ) • muSum A (ψ.1 Z) t)
    rw [map_add, Pi.add_apply, pull_add _ _ (isArrowLinear_mu A), smul_add]
    abel)
  map_smul' c φ := Subtype.ext (funext fun Z => funext fun t => by
    change pull (c • φ) A.μ t - (m.negOnePow : ℤ) • muSum A (c • φ.1 Z) t =
      c • (pull φ A.μ t - (m.negOnePow : ℤ) • muSum A (φ.1 Z) t)
    rw [map_smul, Pi.smul_apply, pull_smul _ _ (isArrowLinear_mu A), smul_sub, smul_comm c])

theorem muSum_cons {g : Path X Y → M} (hg : IsArrowLinear g) (p : Path X Z) (e : Z ⟶ Y) :
    muSum A g (p.cons e) =
      (splitSum p fun _ a r => splitSum r fun _ b c =>
        ((shiftedSign a).negOnePow : ℤ) • g ((a.cons (muArrow A b)).comp (c.cons e))) +
      splitSum p fun _ a b =>
        ((shiftedSign a).negOnePow : ℤ) • g (a.cons (muArrow A (b.cons e))) := by
  have h := muSum_cons_comp A (g := g) p e .nil
  simp only [splitSum_nil, Path.comp_nil] at h
  rw [h, add_eq_left]
  have h' : hg.insert (p.cons e) .nil (A.μ .nil) = _ := hg.insert_apply _ .nil (muArrow A .nil)
  rw [A.μ_nil, map_zero] at h'
  exact (congrArg _ h'.symm).trans (smul_zero _)

/-- **The commutator of an operator with the differential** is the action of its differential. -/
theorem pull_muSum (φ : operators Q X Y m) {g : Path Z Y → M} (hg : IsArrowLinear g)
    (t : Path Z X) : pull φ (muSum A g) t =
      (m.negOnePow : ℤ) • muSum A (pull φ g) t + pull (opDiff A φ) g t := by
  let S₁ := splitSum t fun _ a r => splitSum r fun _ b r' => splitSum r' fun _ c v =>
    ((m * shiftedSign (a.comp (b.comp c))).negOnePow : ℤ) • ((shiftedSign a).negOnePow : ℤ) •
      g ((a.cons (muArrow A b)).comp (c.cons (opArrow φ v)))
  let S₂ := splitSum t fun _ a r => splitSum r fun _ b v =>
    ((m * shiftedSign (a.comp b)).negOnePow : ℤ) • ((shiftedSign a).negOnePow : ℤ) •
      g (a.cons (muArrow A (b.cons (opArrow φ v))))
  let T := splitSum t fun _ a r => splitSum r fun _ a' r' => splitSum r' fun _ b c =>
    ((shiftedSign (a.comp a')).negOnePow : ℤ) • ((m * shiftedSign a).negOnePow : ℤ) •
      g (a.cons (opArrow φ ((a'.cons (muArrow A b)).comp c)))
  have h1 : pull φ (muSum A g) t = S₁ + S₂ := by
    have e1 := (splitSum_assoc t fun _ _ a r v => splitSum r fun _ b c =>
      ((m * shiftedSign (a.comp (b.comp c))).negOnePow : ℤ) • ((shiftedSign a).negOnePow : ℤ) •
        g ((a.cons (muArrow A b)).comp (c.cons (opArrow φ v)))).trans
      (splitSum_congr t fun _ a s => splitSum_assoc s fun _ _ b c v => _)
    have e2 := splitSum_assoc t fun _ _ a b v =>
      ((m * shiftedSign (a.comp b)).negOnePow : ℤ) • ((shiftedSign a).negOnePow : ℤ) •
        g (a.cons (muArrow A (b.cons (opArrow φ v))))
    refine Eq.trans ?_ (congrArg₂ (· + ·) e1 e2)
    rw [pull_apply, ← splitSum_add]
    refine splitSum_congr t fun _ u v => ?_
    rw [muSum_cons A hg, smul_add, splitSum_zsmul, splitSum_zsmul]
    refine congrArg₂ _ (splitSum_congr_mem u fun _ a r h => ?_)
      (splitSum_congr_mem u fun _ a b h => ?_)
    · rw [splitSum_zsmul]
      refine splitSum_congr_mem r fun _ b c h' => ?_
      rw [h', h]
    · rw [h]
  have h2 : (m.negOnePow : ℤ) • muSum A (pull φ g) t = S₁ + (m.negOnePow : ℤ) • T := by
    have e1 := (splitSum_congr t fun _ u r => splitSum_comm r u fun _ b c _ a a' =>
      ((shiftedSign (a.comp a')).negOnePow : ℤ) • ((m * shiftedSign a).negOnePow : ℤ) •
        g (a.cons (opArrow φ ((a'.cons (muArrow A b)).comp c)))).trans
      (splitSum_assoc t fun _ _ a a' r => splitSum r fun _ b c => _)
    refine Eq.trans ?_ (congrArg (S₁ + (m.negOnePow : ℤ) • ·) e1)
    rw [muSum_apply, splitSum_zsmul, splitSum_zsmul, ← splitSum_add]
    refine splitSum_congr t fun _ a r => ?_
    rw [splitSum_zsmul, splitSum_zsmul, ← splitSum_add]
    refine splitSum_congr r fun _ b c => ?_
    rw [pull_apply, splitSum_cons_comp, smul_add, smul_add, add_comm]
    simp only [splitSum_zsmul]
    refine congrArg₂ _ (splitSum_congr c fun _ c v => ?_)
      (splitSum_congr_mem a fun _ a' a'' h => ?_)
    · simp only [negOnePow_smul_smul, shiftedSign_comp, shiftedSign_muArrow]
      exact congrArg (· • _) (negOnePow_eq_of_even ⟨m, by ring⟩)
    · rw [h]
  have h3 : pull (opDiff A φ) g t = S₂ - (m.negOnePow : ℤ) • T := by
    rw [splitSum_zsmul, sub_eq_add_neg, ← neg_one_zsmul, splitSum_zsmul, ← splitSum_add, pull_apply]
    refine splitSum_congr t fun _ a r => ?_
    rw [← insert_opArrow (opDiff A φ) hg]
    change _ • hg.insert a .nil (pull φ A.μ r - (m.negOnePow : ℤ) • muSum A (φ.1 _) r) = _
    rw [map_sub, map_zsmul, ← LinearMap.toAddMonoidHom_coe, pull_apply, muSum_apply, splitSum_map,
      splitSum_map, smul_sub, neg_one_zsmul, ← sub_eq_add_neg, splitSum_zsmul, smul_comm,
      splitSum_zsmul]
    refine congrArg₂ _ (splitSum_congr r fun _ b v => ?_)
      (congrArg _ (splitSum_congr r fun _ a' r' => ?_))
    · rw [map_zsmul, negOnePow_smul_smul, negOnePow_smul_smul, shiftedSign_comp]
      refine congrArg₂ _ (by ring_nf) (hg.insert_apply a .nil (muArrow A _))
    · rw [splitSum_map, splitSum_zsmul]
      refine splitSum_congr r' fun _ b c => ?_
      rw [map_zsmul, negOnePow_smul_smul, negOnePow_smul_smul, shiftedSign_comp]
      refine congrArg₂ _ (by ring_nf) (hg.insert_apply a .nil (opArrow φ _))
  rw [h1, h2, h3]
  abel

theorem opComp_assoc {V : Q.Obj} (φ : operators Q X Y l) (ψ : operators Q Y Z m)
    (χ : operators Q Z V n) (hψ : ψ.1 Y .nil = 0) :
    (opComp φ (opComp ψ χ)).1 = (opComp (opComp φ ψ) χ).1 :=
  funext fun W => funext fun t => pull_pull φ ψ hψ (χ.2 W).1 t

theorem muSum_mu : muSum A (A.μ : Path X Y → Q.Hom X Y) = 0 := funext (relation_splitSum A)

theorem opDiff_opDiff (φ : operators Q X Y m) : (opDiff A (opDiff A φ)).1 = 0 := by
  funext Z t
  have h1 := pull_muSum A φ (isArrowLinear_mu A) t
  have h2 := muSum_muSum A (φ.2 Z).1 t
  rw [muSum_mu, map_zero, Pi.zero_apply, eq_comm, add_eq_zero_iff_eq_neg'] at h1
  change pull (opDiff A φ) A.μ t - ((m + 1).negOnePow : ℤ) •
    muSum A (pull φ A.μ - (m.negOnePow : ℤ) • muSum A (φ.1 Z)) t = 0
  rw [h1, map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply, h2, negOnePow_succ]
  simp

theorem opDiff_opComp (φ : operators Q X Y m) (ψ : operators Q Y Z n) (hψ : ψ.1 Y .nil = 0) :
    (opDiff A (opComp φ ψ)).1 =
      (opComp φ (opDiff A ψ)).1 + (n.negOnePow : ℤ) • (opComp (opDiff A φ) ψ).1 := by
  funext W t
  have h1 := pull_muSum A φ (ψ.2 W).1 t
  have h2 := pull_pull φ ψ hψ (isArrowLinear_mu A) t
  change pull (opComp φ ψ) A.μ t - ((m + n).negOnePow : ℤ) • muSum A (pull φ (ψ.1 W)) t =
    pull φ (pull ψ A.μ - (n.negOnePow : ℤ) • muSum A (ψ.1 W)) t +
      (n.negOnePow : ℤ) • pull (opDiff A φ) (ψ.1 W) t
  rw [← h2, map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply, h1, smul_add, negOnePow_smul_smul,
    add_comm n]
  abel

end

end ChainFactorization

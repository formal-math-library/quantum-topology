import Canon.CategoryTheory.Linear.DifferentialGraded.AInfinity
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.LinearAlgebra.TensorAlgebra.Basic

/-!
# The Hochschild chain complex of an A∞ category

An A∞ category is given here by operations `μ` on composable paths of morphisms of a graded
linear quiver `Q`, the first arrow of a path being applied first.  A Hochschild chain is a linear
combination of non-empty closed paths, a closed path standing for the tensor product of its
arrows.  Its boundary applies some `μ` to a block of cyclically consecutive arrows; only a block
that contains the first arrow may run past the end of the path.

## Main definitions

* `ChainFactorization.hochschildChainComplex A`: the Hochschild chain complex of `A`.
-/

universe w u

open CategoryTheory GradedLinearQuiver Quiver

namespace ChainFactorization

noncomputable section

variable {K : Type w} [CommRing K] (Q : GradedLinearQuiver.{w, u} K)

/-- All morphism modules of the quiver, added up. -/
abbrev Arrows : Type u := DirectSum (Q.Obj × Q.Obj) fun p => Q.Hom p.1 p.2

open Classical in
/-- The morphisms from `X` to `Y`, inside the sum of all morphism modules. -/
def arrowsIncl (X Y : Q.Obj) : Q.Hom X Y →ₗ[K] Arrows Q :=
  DirectSum.lof K (Q.Obj × Q.Obj) (fun p => Q.Hom p.1 p.2) (X, Y)

/-- A morphism from `X` to `Y` as a word of length one. -/
def letter (X Y : Q.Obj) : Q.Hom X Y →ₗ[K] TensorAlgebra K (Arrows Q) :=
  TensorAlgebra.ι K ∘ₗ arrowsIncl Q X Y

variable {Q}

/-- The tensor product of the arrows of a path, in their order. -/
def pathWord {X : Q.Obj} : ∀ {Y : Q.Obj}, Path X Y → TensorAlgebra K (Arrows Q)
  | _, .nil => 1
  | _, .cons (b := Y) p e => pathWord p * letter Q Y _ e.2.1

/-- The sum of a function over all ways to cut a path in two. -/
def splitSum {M : Type*} [AddCommGroup M] {X Y : Q.Obj} (t : Path X Y)
    (F : ∀ Z, Path X Z → Path Z Y → M) : M :=
  ((splits t).map fun a => F a.1 a.2.1 a.2.2).sum

/-- The degree of a path in the suspension, which lowers the degree of each arrow by one; signs
of moving arrows past each other are formed with it. -/
def shiftedSign {X Y : Q.Obj} (p : Path X Y) : ℤ := pathDeg p - p.length

/-- The boundary of a closed path `t`: the sum over the blocks `v` inside `t` that avoid the first
arrow, `u ⊗ μ(v) ⊗ x` with sign `(-1)` to the suspended degree of `u`, and over the blocks `x u`
that contain it, `μ(x u) ⊗ v`, with the sign of moving the end `x` to the front. -/
def boundary (A : AInfinityCategory Q) {X : Q.Obj} (t : Path X X) :
    TensorAlgebra K (Arrows Q) :=
  splitSum t (fun Z u r => if u.length = 0 then 0 else
      splitSum r fun W v x => ((shiftedSign u).negOnePow : ℤ) •
        (pathWord u * letter Q Z W (A.μ v) * pathWord x)) +
    splitSum t (fun Z P x => splitSum P fun W u v => if u.length = 0 then 0 else
      ((shiftedSign x * shiftedSign P).negOnePow : ℤ) •
        (letter Q Z W (A.μ (x.comp u)) * pathWord v))

/-- A function of paths between two fixed objects is linear in each arrow. -/
def IsArrowLinear {M : Type*} [AddCommGroup M] [Module K M] {X Y : Q.Obj}
    (G : Path X Y → M) : Prop :=
  ∀ (Z W : Q.Obj) (n : ℤ) (p : Path X Z) (c : K) (f g : Q.homDeg Z W n)
    (s : Path W Y), G ((p.cons ⟨n, c • f + g⟩).comp s) =
      c • G ((p.cons ⟨n, f⟩).comp s) + G ((p.cons ⟨n, g⟩).comp s)

/-- A combination in one arrow gives the combination of the values. -/
theorem IsArrowLinear.map_combination {M : Type*} [AddCommGroup M] [Module K M] {X Y : Q.Obj}
    {G : Path X Y → M} (h : IsArrowLinear G) {Z W : Q.Obj} {n : ℤ} (p : Path X Z) (c : K)
    (f g : Q.homDeg Z W n) (s : Path W Y) : G ((p.cons ⟨n, c • f + g⟩).comp s) =
      c • G ((p.cons ⟨n, f⟩).comp s) + G ((p.cons ⟨n, g⟩).comp s) :=
  h _ _ _ p c f g s

theorem pathWord_comp {X Y : Q.Obj} (p : Path X Y) :
    ∀ {Z : Q.Obj} (s : Path Y Z), pathWord (p.comp s) = pathWord p * pathWord s
  | _, .nil => (mul_one _).symm
  | _, .cons s e => by
    rw [Path.comp_cons, pathWord, pathWord, pathWord_comp p s, mul_assoc]

theorem pathDeg_comp {X Y : Q.Obj} (p : Path X Y) :
    ∀ {Z : Q.Obj} (s : Path Y Z), pathDeg (p.comp s) = pathDeg p + pathDeg s
  | _, .nil => (add_zero _).symm
  | _, .cons s e => by
    rw [Path.comp_cons, pathDeg, pathDeg, pathDeg_comp p s, add_assoc]

theorem shiftedSign_comp {X Y Z : Q.Obj} (p : Path X Y) (s : Path Y Z) :
    shiftedSign (p.comp s) = shiftedSign p + shiftedSign s := by
  simp only [shiftedSign, pathDeg_comp, Path.length_comp, Nat.cast_add]
  ring

/-- Changing an arrow for another of the same degree keeps the suspended degree. -/
theorem shiftedSign_update {X Y Z W : Q.Obj} {n : ℤ} (p : Path X Z) (f g : Q.homDeg Z W n)
    (s : Path W Y) :
    shiftedSign ((p.cons ⟨n, f⟩).comp s) = shiftedSign ((p.cons ⟨n, g⟩).comp s) := by
  simp only [shiftedSign_comp]
  rfl

/-- The ways to cut a path with a marked arrow: before the arrow, or after it. -/
theorem splits_cons_comp {X Y Z : Q.Obj} (p : Path X Y) (e : Y ⟶ Z) :
    ∀ {V : Q.Obj} (s : Path Z V), splits ((p.cons e).comp s) =
      (splits p).map (fun a => ⟨a.1, a.2.1, (a.2.2.cons e).comp s⟩) ++
        (splits s).map (fun a => ⟨a.1, (p.cons e).comp a.2.1, a.2.2⟩)
  | _, .nil => by simp only [Path.comp_nil, splits, List.map_cons, List.map_nil]
  | _, .cons s e' => by
    rw [Path.comp_cons, splits, splits, splits_cons_comp p e s]
    simp only [List.map_append, List.map_map, List.append_assoc, List.map_cons, List.map_nil,
      Path.comp_cons, Function.comp_def]

theorem splitSum_cons_comp {M : Type*} [AddCommGroup M] {X Y Z V : Q.Obj} (p : Path X Y)
    (e : Y ⟶ Z) (s : Path Z V) (F : ∀ U, Path X U → Path U V → M) :
    splitSum ((p.cons e).comp s) F =
      splitSum p (fun U a b => F U a ((b.cons e).comp s)) +
        splitSum s (fun U a b => F U ((p.cons e).comp a) b) := by
  simp only [splitSum, splits_cons_comp, List.map_append, List.sum_append, List.map_map,
    Function.comp_def]

theorem splitSum_add {M : Type*} [AddCommGroup M] {X Y : Q.Obj} (t : Path X Y)
    (F G : ∀ U, Path X U → Path U Y → M) :
    splitSum t (fun U a b => F U a b + G U a b) = splitSum t F + splitSum t G :=
  List.sum_map_add ..

theorem splitSum_map {M N : Type*} [AddCommGroup M] [AddCommGroup N] (L : M →+ N) {X Y : Q.Obj}
    (t : Path X Y) (F : ∀ U, Path X U → Path U Y → M) :
    L (splitSum t F) = splitSum t (fun U a b => L (F U a b)) := by
  simp only [splitSum, map_list_sum, List.map_map, Function.comp_def]

theorem splitSum_smul {M : Type*} [AddCommGroup M] [Module K M] (c : K) {X Y : Q.Obj}
    (t : Path X Y) (F : ∀ U, Path X U → Path U Y → M) :
    splitSum t (fun U a b => c • F U a b) = c • splitSum t F := by
  simp only [splitSum, List.smul_sum, List.map_map, Function.comp_def]

theorem splitSum_congr {M : Type*} [AddCommGroup M] {X Y : Q.Obj} (t : Path X Y)
    {F G : ∀ U, Path X U → Path U Y → M} (h : ∀ U a b, F U a b = G U a b) :
    splitSum t F = splitSum t G := by
  simp only [splitSum, h]

section ArrowLinear

variable {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {X Y : Q.Obj}

omit [Module K M] in
theorem isArrowLinear_zero [Module K M] : IsArrowLinear (fun _ : Path X Y => (0 : M)) :=
  fun _ _ _ _ c _ _ _ => by simp only [smul_zero, add_zero]

theorem IsArrowLinear.map {G : Path X Y → M} (hG : IsArrowLinear G) (L : M →ₗ[K] N) :
    IsArrowLinear fun t => L (G t) := fun _ _ _ p c f g s => by
  beta_reduce
  rw [hG.map_combination p c f g s, map_add, map_smul]

theorem IsArrowLinear.add {G H : Path X Y → M} (hG : IsArrowLinear G) (hH : IsArrowLinear H) :
    IsArrowLinear fun t => G t + H t := fun _ _ _ p c f g s => by
  beta_reduce
  rw [hG.map_combination p c f g s, hH.map_combination p c f g s, smul_add]
  abel

theorem IsArrowLinear.signSmul {G : Path X Y → M} (hG : IsArrowLinear G) (φ : ℤ → ℤ) :
    IsArrowLinear fun t => φ (shiftedSign t) • G t := fun _ _ _ p c f g s => by
  beta_reduce
  rw [hG.map_combination p c f g s, shiftedSign_update p (c • f + g) f s, shiftedSign_update p g f s, smul_add,
    smul_comm]

theorem IsArrowLinear.iteLength {G : Path X Y → M} (hG : IsArrowLinear G) :
    IsArrowLinear fun t => if t.length = 0 then 0 else G t := fun _ _ _ p c f g s => by
  beta_reduce
  have h : ∀ e : _ ⟶ _, ((p.cons e).comp s).length = p.length + 1 + s.length := fun e => by
    rw [Path.length_comp, Path.length_cons]
  simp only [h, if_neg (show p.length + 1 + s.length ≠ 0 by omega)]
  exact hG.map_combination p c f g s

theorem isArrowLinear_splitSum {F : ∀ U, Path X U → Path U Y → M}
    (h₁ : ∀ U b, IsArrowLinear fun a => F U a b) (h₂ : ∀ U a, IsArrowLinear (F U a)) :
    IsArrowLinear fun t => splitSum t F := fun Z W n p c f g s => by
  beta_reduce
  simp only [splitSum_cons_comp]
  rw [splitSum_congr p (fun U a b => (h₂ U a).map_combination b c f g s),
    splitSum_congr s (fun U a b => (h₁ U b).map_combination p c f g a), splitSum_add, splitSum_add,
    splitSum_smul, splitSum_smul, smul_add]
  abel

end ArrowLinear

theorem isArrowLinear_pathWord {X Y : Q.Obj} : IsArrowLinear (pathWord : Path X Y → _) :=
  fun Z W n p c f g s => by
    simp only [pathWord_comp, pathWord, Submodule.coe_add, Submodule.coe_smul, map_add,
      map_smul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm]

theorem isArrowLinear_mu (A : AInfinityCategory Q) {X Y : Q.Obj} :
    IsArrowLinear (A.μ : Path X Y → _) := fun _ _ _ p c f g s => by
  rw [A.μ_add p (c • f) g s, A.μ_smul p c f s]

theorem isArrowLinear_mu_comp_left (A : AInfinityCategory Q) {X Y Z : Q.Obj} (u : Path Y Z) :
    IsArrowLinear fun x : Path X Y => A.μ (x.comp u) := fun _ _ _ p c f g s => by
  beta_reduce
  simp only [Path.comp_assoc]
  exact (isArrowLinear_mu A).map_combination p c f g (s.comp u)

theorem isArrowLinear_mu_comp_right (A : AInfinityCategory Q) {X Y Z : Q.Obj} (x : Path X Y) :
    IsArrowLinear fun u : Path Y Z => A.μ (x.comp u) := fun _ _ _ p c f g s => by
  beta_reduce
  simp only [← Path.comp_assoc, Path.comp_cons]
  exact (isArrowLinear_mu A).map_combination (x.comp p) c f g s

theorem isArrowLinear_const_smul {M : Type*} [AddCommGroup M] [Module K M] {X Y : Q.Obj}
    {G : Path X Y → M} (hG : IsArrowLinear G) (m : ℤ) : IsArrowLinear fun t => m • G t :=
  fun _ _ _ p c f g s => by
    beta_reduce
    rw [hG.map_combination p c f g s, smul_add, smul_comm]

theorem isArrowLinear_block (A : AInfinityCategory Q) {X U : Q.Obj} (u : Path X U) {Y : Q.Obj} :
    IsArrowLinear fun r : Path U Y => splitSum r fun W v x =>
      ((shiftedSign u).negOnePow : ℤ) •
        (pathWord u * letter Q U W (A.μ v) * pathWord x) := by
  refine isArrowLinear_splitSum (fun W x => ?_) (fun W v => ?_)
  · exact isArrowLinear_const_smul (((isArrowLinear_mu A).map (letter Q U W)).map
      (LinearMap.mulRight K (pathWord x) ∘ₗ LinearMap.mulLeft K (pathWord u))) _
  · exact isArrowLinear_const_smul (isArrowLinear_pathWord.map
      (LinearMap.mulLeft K (pathWord u * letter Q U W (A.μ v)))) _

theorem isArrowLinear_block_left (A : AInfinityCategory Q) {X U Y : Q.Obj} (r : Path U Y) :
    IsArrowLinear fun u : Path X U => splitSum r fun W v x =>
      ((shiftedSign u).negOnePow : ℤ) •
        (pathWord u * letter Q U W (A.μ v) * pathWord x) := fun _ _ _ p c f g s => by
  beta_reduce
  rw [← splitSum_smul, ← splitSum_add]
  refine splitSum_congr r fun W v x => ?_
  have h := isArrowLinear_pathWord.map_combination p c f g s
  rw [shiftedSign_update p (c • f + g) g s, shiftedSign_update p f g s, h, add_mul, add_mul,
    smul_add, smul_mul_assoc, smul_mul_assoc, smul_comm]

/-- The summand of the boundary for a block that runs past the end of the path. -/
def wrapTerm (A : AInfinityCategory Q) {X Z W : Q.Obj} (x : Path Z X) (u : Path X W)
    (v : Path W Z) : TensorAlgebra K (Arrows Q) :=
  if u.length = 0 then 0 else
    ((shiftedSign x * shiftedSign (u.comp v)).negOnePow : ℤ) •
      (letter Q Z W (A.μ (x.comp u)) * pathWord v)

theorem splitSum_congr_mem {M : Type*} [AddCommGroup M] {X Y : Q.Obj} (t : Path X Y)
    {F G : ∀ U, Path X U → Path U Y → M}
    (h : ∀ U a b, a.comp b = t → F U a b = G U a b) : splitSum t F = splitSum t G := by
  have hm : ∀ {Y : Q.Obj} (t : Path X Y) (a), a ∈ splits t → a.2.1.comp a.2.2 = t := by
    intro Y t
    induction t with
    | nil =>
      intro a ha
      rw [splits, List.mem_singleton] at ha
      subst ha
      rfl
    | cons t e ih =>
      intro a ha
      rw [splits, List.mem_append, List.mem_map, List.mem_singleton] at ha
      rcases ha with ⟨b, hb, rfl⟩ | rfl
      · rw [Path.comp_cons, ih b hb]
      · rfl
  simp only [splitSum]
  exact congrArg List.sum (List.map_congr_left fun a ha => h _ _ _ (hm t a ha))

theorem wrap_eq (A : AInfinityCategory Q) {X : Q.Obj} (t : Path X X) :
    (splitSum t fun Z P x => splitSum P fun W u v => if u.length = 0 then 0 else
      ((shiftedSign x * shiftedSign P).negOnePow : ℤ) •
        (letter Q Z W (A.μ (x.comp u)) * pathWord v)) =
      splitSum t fun _ P x => splitSum P fun _ u v => wrapTerm A x u v :=
  splitSum_congr t fun _ P _ => splitSum_congr_mem P fun _ u v h => by rw [wrapTerm, h]

theorem isArrowLinear_wrapTerm_left (A : AInfinityCategory Q) {X Z W : Q.Obj} (x : Path Z X)
    (v : Path W Z) : IsArrowLinear fun u : Path X W => wrapTerm A x u v := by
  refine IsArrowLinear.iteLength (fun _ _ _ p c f g s => ?_)
  rw [shiftedSign_comp _ v, shiftedSign_comp _ v, shiftedSign_comp _ v,
    shiftedSign_update p (c • f + g) g s, shiftedSign_update p f g s]
  exact (isArrowLinear_const_smul ((isArrowLinear_mu_comp_right A x).map
    (LinearMap.mulRight K (pathWord v) ∘ₗ letter Q Z W)) _).map_combination p c f g s

theorem isArrowLinear_wrapTerm_right (A : AInfinityCategory Q) {X Z W : Q.Obj} (x : Path Z X)
    (u : Path X W) : IsArrowLinear fun v : Path W Z => wrapTerm A x u v := by
  by_cases h : u.length = 0
  · simp only [wrapTerm, if_pos h]
    exact isArrowLinear_zero
  · refine fun _ _ _ p c f g s => ?_
    beta_reduce
    simp only [wrapTerm, if_neg h, shiftedSign_comp u]
    rw [shiftedSign_update p (c • f + g) g s, shiftedSign_update p f g s]
    exact (isArrowLinear_const_smul (isArrowLinear_pathWord.map
      (LinearMap.mulLeft K (letter Q Z W (A.μ (x.comp u))))) _).map_combination p c f g s

theorem isArrowLinear_wrapTerm_end (A : AInfinityCategory Q) {X Z W : Q.Obj} (u : Path X W)
    (v : Path W Z) : IsArrowLinear fun x : Path Z X => wrapTerm A x u v := by
  by_cases h : u.length = 0
  · simp only [wrapTerm, if_pos h]
    exact isArrowLinear_zero
  · refine fun _ _ _ p c f g s => ?_
    beta_reduce
    simp only [wrapTerm, if_neg h]
    rw [shiftedSign_update p (c • f + g) g s, shiftedSign_update p f g s]
    exact (isArrowLinear_const_smul ((isArrowLinear_mu_comp_left A u).map
      (LinearMap.mulRight K (pathWord v) ∘ₗ letter Q Z W)) _).map_combination p c f g s

theorem isArrowLinear_splitSum_const {M : Type*} [AddCommGroup M] [Module K M] {X Y A B : Q.Obj}
    (r : Path A B) {F : ∀ U, Path A U → Path U B → Path X Y → M}
    (h : ∀ U a b, IsArrowLinear (F U a b)) :
    IsArrowLinear fun t => splitSum r fun U a b => F U a b t := fun _ _ _ p c f g s => by
  beta_reduce
  rw [← splitSum_smul, ← splitSum_add]
  exact splitSum_congr r fun U a b => (h U a b).map_combination p c f g s

/-- The boundary is linear in each arrow of the closed path. -/
theorem boundary_linear (A : AInfinityCategory Q) {X : Q.Obj} :
    IsArrowLinear (boundary A : Path X X → _) := by
  have e : (boundary A : Path X X → _) = fun t =>
      splitSum t (fun Z u r => if u.length = 0 then 0 else
        splitSum r fun W v x => ((shiftedSign u).negOnePow : ℤ) •
          (pathWord u * letter Q Z W (A.μ v) * pathWord x)) +
      splitSum t (fun Z P x => splitSum P fun W u v => wrapTerm A x u v) := funext fun t => by
    rw [boundary, wrap_eq]
  rw [e]
  refine IsArrowLinear.add (isArrowLinear_splitSum (fun U r => ?_) (fun U u => ?_))
    (isArrowLinear_splitSum (fun U x => ?_) (fun U P => ?_))
  · exact IsArrowLinear.iteLength (isArrowLinear_block_left A r)
  · by_cases h : u.length = 0
    · simp only [if_pos h]
      exact isArrowLinear_zero
    · simp only [if_neg h]
      exact isArrowLinear_block A u
  · exact isArrowLinear_splitSum (fun W v => isArrowLinear_wrapTerm_left A x v)
      (fun W u => isArrowLinear_wrapTerm_right A x u)
  · exact isArrowLinear_splitSum_const P fun W u v => isArrowLinear_wrapTerm_end A u v

/-- A function on paths with any ends, linear in each arrow, that may also be asked for a value
before a path has begun. -/
def states (Q : GradedLinearQuiver.{w, u} K) (M : Type*) [AddCommGroup M] [Module K M] :
    Submodule K (Option (Σ X Y : Q.Obj, Path X Y) → M) where
  carrier := {F | ∀ X Y, IsArrowLinear fun t : Path X Y => F (some ⟨X, Y, t⟩)}
  zero_mem' _ _ := isArrowLinear_zero
  add_mem' hF hG X Y := (hF X Y).add (hG X Y)
  smul_mem' c _ hF X Y := (hF X Y).map (c • LinearMap.id)

open Classical in
/-- Appending an arrow before evaluating. -/
def appendArrow {M : Type*} [AddCommGroup M] {X Y : Q.Obj} (e : X ⟶ Y)
    (F : Option (Σ X Y : Q.Obj, Path X Y) → M) : Option (Σ X Y : Q.Obj, Path X Y) → M
  | none => F (some ⟨X, Y, Path.nil.cons e⟩)
  | some ⟨A, B, p⟩ => if h : B = X then F (some ⟨A, Y, (h ▸ p : Path A X).cons e⟩) else 0

/-- Appending a homogeneous morphism, as an operator on states that is linear in it. -/
def actHomogeneous (Q : GradedLinearQuiver.{w, u} K) (M : Type*) [AddCommGroup M] [Module K M]
    (X Y : Q.Obj) (n : ℤ) : Q.homDeg X Y n →ₗ[K] Module.End K (states Q M) := by
  have lin : ∀ (c : K) (f g : Q.homDeg X Y n) (F : states Q M) (q),
      appendArrow (M := M) (⟨n, c • f + g⟩ : X ⟶ Y) F.1 q =
        c • appendArrow (⟨n, f⟩ : X ⟶ Y) F.1 q + appendArrow (⟨n, g⟩ : X ⟶ Y) F.1 q := by
    rintro c f g ⟨F, hF⟩ (_ | ⟨A, B, p⟩)
    · exact (hF X Y).map_combination .nil c f g .nil
    · by_cases h : B = X
      · subst h
        simp only [appendArrow, dif_pos]
        exact (hF A Y).map_combination p c f g .nil
      · simp only [appendArrow, dif_neg h, smul_zero, add_zero]
  refine LinearMap.mk₂ K (fun f F => ⟨appendArrow (⟨n, f⟩ : X ⟶ Y) F.1, ?_⟩)
    (fun f g F => ?_) (fun c f F => ?_) (fun f F G => ?_) (fun c f F => ?_)
  · refine fun A B Z W m p c a b s => ?_
    beta_reduce
    by_cases h : B = X
    · subst h
      simp only [appendArrow, dif_pos]
      exact (F.2 A Y).map_combination p c a b (s.cons ⟨n, f⟩)
    · simp only [appendArrow, dif_neg h, smul_zero, add_zero]
  · refine Subtype.ext (funext fun q => ?_)
    have h := lin 1 f g F q
    rw [one_smul, one_smul] at h
    exact h
  · refine Subtype.ext (funext fun q => ?_)
    have h₀ := lin 1 0 0 F q
    rw [one_smul, one_smul, add_zero, left_eq_add] at h₀
    have h := lin c f 0 F q
    rw [add_zero, h₀, add_zero] at h
    exact h
  · refine Subtype.ext (funext fun q => ?_)
    rcases q with _ | ⟨A, B, p⟩
    · rfl
    · by_cases h : B = X
      · subst h; simp [appendArrow]
      · simp [appendArrow, h]
  · refine Subtype.ext (funext fun q => ?_)
    rcases q with _ | ⟨A, B, p⟩
    · rfl
    · by_cases h : B = X
      · subst h; simp [appendArrow]
      · simp [appendArrow, h]

open Classical in
/-- Appending an arbitrary morphism, by its homogeneous components. -/
def actArrows (Q : GradedLinearQuiver.{w, u} K) (M : Type*) [AddCommGroup M] [Module K M] :
    Arrows Q →ₗ[K] Module.End K (states Q M) :=
  DirectSum.toModule K _ _ fun p =>
    DirectSum.toModule K ℤ _ (actHomogeneous Q M p.1 p.2) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap (Q.homDeg p.1 p.2))
        (Q.isInternal p.1 p.2)).symm.toLinearMap

theorem actArrows_incl {M : Type*} [AddCommGroup M] [Module K M] {X Y : Q.Obj} (e : X ⟶ Y) :
    actArrows Q M (arrowsIncl Q X Y e.2.1) = actHomogeneous Q M X Y e.1 e.2 := by
  classical
  rw [actArrows, arrowsIncl, DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_coe,
    (LinearEquiv.symm_apply_eq _).mpr
      (by erw [LinearEquiv.ofBijective_apply, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of] :
        e.2.1 = LinearEquiv.ofBijective (DirectSum.coeLinearMap (Q.homDeg X Y)) (Q.isInternal X Y)
          (DirectSum.lof K ℤ (fun n => Q.homDeg X Y n) e.1 e.2)),
    DirectSum.toModule_lof]

/-- The linear map on tensors that is given on the word of every non-empty path by a function of
paths that is linear in each arrow. -/
def extend {M : Type*} [AddCommGroup M] [Module K M] (F : states Q M) :
    TensorAlgebra K (Arrows Q) →ₗ[K] M where
  toFun w := (TensorAlgebra.lift K (actArrows Q M) w F).1 none
  map_add' a b := by simp
  map_smul' c a := by simp

theorem extend_pathWord {M : Type*} [AddCommGroup M] [Module K M] {X Z : Q.Obj} (p : Path X Z) :
    ∀ {Y : Q.Obj} (e : Z ⟶ Y) (F : states Q M),
      extend F (pathWord (p.cons e)) = F.1 (some ⟨X, Y, p.cons e⟩) := by
  induction p with
  | nil =>
    intro Y e F
    show (TensorAlgebra.lift K (actArrows Q M) (pathWord (Path.nil.cons e)) F).1 none = _
    rw [pathWord, pathWord, one_mul, letter, LinearMap.comp_apply, TensorAlgebra.lift_ι_apply,
      actArrows_incl]
    rfl
  | cons p e' ih =>
    intro Y e F
    show (TensorAlgebra.lift K (actArrows Q M) (pathWord ((p.cons e').cons e)) F).1 none = _
    rw [pathWord, map_mul, Module.End.mul_apply, letter, LinearMap.comp_apply,
      TensorAlgebra.lift_ι_apply, actArrows_incl]
    refine (ih e' _).trans ?_
    exact dif_pos rfl

open Classical in
/-- The boundary as a function of paths with any ends, zero on paths that are not closed. -/
def boundaryState (A : AInfinityCategory Q) : states Q (TensorAlgebra K (Arrows Q)) :=
  ⟨fun q => q.elim 0 fun ⟨X, Y, t⟩ =>
      if h : Y = X then boundary A (h ▸ t : Path X X) else 0,
    fun X Y => by
      by_cases h : Y = X
      · subst h
        simp only [Option.elim_some, dif_pos]
        exact boundary_linear A
      · simp only [Option.elim_some, dif_neg h]
        exact isArrowLinear_zero⟩

/-- The boundary, extended linearly to tensors of morphisms. -/
def boundaryMap (A : AInfinityCategory Q) :
    TensorAlgebra K (Arrows Q) →ₗ[K] TensorAlgebra K (Arrows Q) :=
  extend (boundaryState A)

/-- On the word of a closed non-empty path the extended boundary is the boundary of the path. -/
theorem boundaryMap_pathWord (A : AInfinityCategory Q) {X : Q.Obj} (t : Path X X)
    (ht : t.length ≠ 0) : boundaryMap A (pathWord t) = boundary A t := by
  rcases t with _ | ⟨p, e⟩
  · exact absurd rfl ht
  · exact (extend_pathWord p e _).trans (by simp [boundaryState])

/-- The value of an operation, as an arrow. -/
abbrev muArrow (A : AInfinityCategory Q) {X Y : Q.Obj} (v : Path X Y) : X ⟶ Y :=
  ⟨_, A.μ v, A.μ_mem v⟩

theorem shiftedSign_muArrow (A : AInfinityCategory Q) {X Y Z : Q.Obj} (u : Path X Y)
    (v : Path Y Z) : shiftedSign (u.cons (muArrow A v)) = shiftedSign u + shiftedSign v + 1 := by
  simp only [shiftedSign, pathDeg, Path.length_cons, Nat.cast_add, Nat.cast_one]
  ring

theorem splitSum_zero {M : Type*} [AddCommGroup M] {X Y : Q.Obj} (t : Path X Y) :
    splitSum t (fun _ _ _ => (0 : M)) = 0 := by
  simp only [splitSum]
  exact List.sum_eq_zero fun x hx => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; rfl

/-- Cutting twice: first at the later place or first at the earlier one. -/
theorem splitSum_assoc {M : Type*} [AddCommGroup M] {X Y : Q.Obj} (t : Path X Y)
    (F : ∀ U V, Path X U → Path U V → Path V Y → M) :
    (splitSum t fun V p c => splitSum p fun U a b => F U V a b c) =
      splitSum t fun U a r => splitSum r fun V b c => F U V a b c := by
  induction t with
  | nil => simp only [splitSum, splits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  | cons t e ih =>
    have hs : ∀ {Z U W : Q.Obj} (q : Path Z U) (G : ∀ V, Path Z V → Path V W → M) (e : U ⟶ W),
        splitSum (q.cons e) G =
          splitSum q (fun V a b => G V a (b.cons e)) + G W (q.cons e) .nil := fun q G e => by
      simp only [splitSum, splits, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hs t _ e, hs t _ e, ih fun U V a b c => F U V a b (c.cons e),
      hs t (fun U a r => splitSum r fun V b c => F U V a b c) e]
    simp only [hs, splitSum_add, add_assoc]
    simp only [splitSum, splits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]

theorem splitSum_comm {M : Type*} [AddCommGroup M] {X Y Z W : Q.Obj} (t : Path X Y)
    (t' : Path Z W) (F : ∀ U, Path X U → Path U Y → ∀ V, Path Z V → Path V W → M) :
    (splitSum t fun U a b => splitSum t' fun V c d => F U a b V c d) =
      splitSum t' fun V c d => splitSum t fun U a b => F U a b V c d := by
  simp only [splitSum]
  induction splits t with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]

/-- Cutting a concatenation: in the first path, or properly inside the second. -/
theorem splitSum_comp {M : Type*} [AddCommGroup M] {X Y : Q.Obj} (p : Path X Y) :
    ∀ {Z : Q.Obj} (s : Path Y Z) (F : ∀ U, Path X U → Path U Z → M),
      splitSum (p.comp s) F = splitSum p (fun U a b => F U a (b.comp s)) +
        splitSum s (fun U a b => if a.length = 0 then 0 else F U (p.comp a) b)
  | _, .nil, F => by
    simp only [Path.comp_nil, splitSum, splits, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Path.length_nil, if_true, add_zero]
  | _, .cons s e, F => by
    have h := splitSum_comp p s fun U a b => F U a (b.cons e)
    simp only [splitSum] at h
    simp only [Path.comp_cons, splitSum, splits, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Path.length_cons, Nat.succ_ne_zero, if_false, h]
    abel

theorem ite_splitSum {M : Type*} [AddCommGroup M] (P : Prop) [Decidable P] {X Y : Q.Obj}
    (t : Path X Y) (F : ∀ U, Path X U → Path U Y → M) :
    (if P then 0 else splitSum t F) = splitSum t fun U a b => if P then 0 else F U a b := by
  split_ifs with h
  · rw [splitSum_zero]
  · rfl

theorem negOnePow_smul_smul {M : Type*} [AddCommGroup M] (i j : ℤ) (x : M) :
    ((i.negOnePow : ℤ) • (j.negOnePow : ℤ) • x) = ((i + j).negOnePow : ℤ) • x := by
  rw [smul_smul, Int.negOnePow_add, Units.val_mul]

theorem negOnePow_eq_of_even {i j : ℤ} (h : Even (i - j)) :
    (i.negOnePow : ℤ) = j.negOnePow := by
  rw [(Int.negOnePow_eq_iff i j).2 h]

theorem negOnePow_succ (i : ℤ) : ((i + 1).negOnePow : ℤ) = -(i.negOnePow : ℤ) := by
  rw [Int.negOnePow_succ, Units.val_neg]

/-- The word of a block inside a path, with its sign. -/
def blockTerm (A : AInfinityCategory Q) {X Z W Y : Q.Obj} (u : Path X Z) (v : Path Z W)
    (x : Path W Y) : TensorAlgebra K (Arrows Q) :=
  ((shiftedSign u).negOnePow : ℤ) • (pathWord u * letter Q Z W (A.μ v) * pathWord x)

theorem boundary_eq (A : AInfinityCategory Q) {X : Q.Obj} (t : Path X X) :
    boundary A t =
      (splitSum t fun _ u r => splitSum r fun _ v x =>
        if u.length = 0 then 0 else blockTerm A u v x) +
      splitSum t fun _ P x => splitSum P fun _ u v => wrapTerm A x u v := by
  rw [boundary, wrap_eq]
  simp only [ite_splitSum, blockTerm]

/-- The part of the square of the boundary in which the second operation is applied to a path in
which a marked arrow stands after `u` and before `x`. -/
theorem boundary_cons_comp (A : AInfinityCategory Q) {X Z W : Q.Obj} (u : Path X Z) (e : Z ⟶ W)
    (x : Path W X) :
    boundary A ((u.cons e).comp x) =
      ((splitSum u fun _ a r => splitSum r fun _ b c =>
          if a.length = 0 then 0 else blockTerm A a b ((c.cons e).comp x)) +
       (splitSum u fun _ a b => splitSum x fun _ c d =>
          if a.length = 0 then 0 else blockTerm A a ((b.cons e).comp c) d) +
       (splitSum x fun _ a r => splitSum r fun _ b c =>
          blockTerm A ((u.cons e).comp a) b c)) +
      ((splitSum u fun _ U r => splitSum r fun _ V y =>
          wrapTerm A ((y.cons e).comp x) U V) +
       (splitSum x fun _ c y => splitSum u fun _ U a =>
          wrapTerm A y U ((a.cons e).comp c)) +
       (splitSum x fun _ c r => splitSum r fun _ V y =>
          wrapTerm A y ((u.cons e).comp c) V)) := by
  have h : ∀ {B : Q.Obj} (a : Path W B), ((u.cons e).comp a).length ≠ 0 := fun a => by
    rw [Path.length_comp, Path.length_cons]; omega
  rw [boundary_eq, splitSum_cons_comp, splitSum_cons_comp]
  simp only [if_neg (h _), splitSum_cons_comp, splitSum_add]
  rw [splitSum_assoc u fun C B U V y => wrapTerm A ((y.cons e).comp x) U V,
    splitSum_assoc x fun C B c V y => wrapTerm A y ((u.cons e).comp c) V]
  abel

theorem wrapTerm_of_pos (A : AInfinityCategory Q) {X Z W : Q.Obj} (x : Path Z X) (u : Path X W)
    (v : Path W Z) (h : u.length ≠ 0) : wrapTerm A x u v =
      ((shiftedSign x * shiftedSign (u.comp v)).negOnePow : ℤ) •
        (letter Q Z W (A.μ (x.comp u)) * pathWord v) :=
  if_neg h

theorem blockTerm_eq (A : AInfinityCategory Q) {X Z W Y : Q.Obj} (u : Path X Z) (v : Path Z W)
    (x : Path W Y) : blockTerm A u v x =
      ((shiftedSign u).negOnePow : ℤ) • pathWord ((u.cons (muArrow A v)).comp x) := by
  rw [blockTerm, pathWord_comp, pathWord]

theorem wrapTerm_eq (A : AInfinityCategory Q) {X Z W : Q.Obj} (x : Path Z X) (u : Path X W)
    (v : Path W Z) : wrapTerm A x u v = if u.length = 0 then 0 else
      ((shiftedSign x * shiftedSign (u.comp v)).negOnePow : ℤ) •
        pathWord ((Path.nil.cons (muArrow A (x.comp u))).comp v) := by
  simp only [wrapTerm, pathWord_comp, pathWord, one_mul]

theorem relation_splitSum (A : AInfinityCategory Q) {X Y : Q.Obj} (q : Path X Y) :
    (splitSum q fun _ a r => splitSum r fun _ b c =>
      ((shiftedSign a).negOnePow : ℤ) • A.μ ((a.cons (muArrow A b)).comp c)) = 0 :=
  A.relation q

/-- Two operations on blocks of a path that does not wrap round cancel. -/
theorem blockTerm_cancel (A : AInfinityCategory Q) {X Y B C D E : Q.Obj} (a : Path X B)
    (b : Path B C) (c : Path C D) (d : Path D E) (e : Path E Y) :
    ((shiftedSign (a.comp (b.comp c))).negOnePow : ℤ) •
        blockTerm A a b ((c.cons (muArrow A d)).comp e) +
      ((shiftedSign a).negOnePow : ℤ) •
        blockTerm A ((a.cons (muArrow A b)).comp c) d e = 0 := by
  simp only [blockTerm, negOnePow_smul_smul, pathWord_comp, pathWord, mul_assoc, shiftedSign_comp,
    shiftedSign_muArrow]
  rw [negOnePow_eq_of_even (i := shiftedSign a + (shiftedSign a + shiftedSign b + 1 + shiftedSign c))
      (j := shiftedSign b + shiftedSign c + 1) ⟨shiftedSign a, by ring⟩,
    negOnePow_eq_of_even (i := shiftedSign a + (shiftedSign b + shiftedSign c) + shiftedSign a)
      (j := shiftedSign b + shiftedSign c) ⟨shiftedSign a, by ring⟩,
    negOnePow_succ, neg_smul, add_neg_cancel]

/-- A block inside the path and a block that wraps round, disjoint from it, cancel. -/
theorem wrapTerm_cancel (A : AInfinityCategory Q) {X B C D E : Q.Obj} (U : Path X B)
    (a : Path B C) (v : Path C D) (c : Path D E) (x : Path E X) (h : U.length ≠ 0) :
    ((shiftedSign (U.comp a)).negOnePow : ℤ) •
        wrapTerm A x U ((a.cons (muArrow A v)).comp c) +
      ((shiftedSign x * shiftedSign (U.comp (a.comp (v.comp c)))).negOnePow : ℤ) •
        blockTerm A ((Path.nil.cons (muArrow A (x.comp U))).comp a) v c = 0 := by
  rw [wrapTerm_of_pos A x U _ h]
  simp only [blockTerm, negOnePow_smul_smul, pathWord_comp, pathWord, one_mul, mul_assoc,
    shiftedSign_comp, shiftedSign_muArrow,
    show ∀ Z : Q.Obj, shiftedSign (Path.nil : Path Z Z) = 0 from fun _ => rfl]
  rw [negOnePow_eq_of_even
      (j := shiftedSign x * (shiftedSign U + (shiftedSign a + (shiftedSign v + shiftedSign c))) +
        (0 + (shiftedSign x + shiftedSign U) + 1 + shiftedSign a) + 1)
      (i := shiftedSign U + shiftedSign a +
        shiftedSign x * (shiftedSign U + (shiftedSign a + shiftedSign v + 1 + shiftedSign c)))
      ⟨-1, by ring⟩, negOnePow_succ, neg_smul, neg_add_cancel]

/-- Blocks nested in a block that avoids the first arrow add up to zero. -/
theorem blockTerm_nested (A : AInfinityCategory Q) {X Y B C : Q.Obj} (a : Path X B)
    (q : Path B C) (d : Path C Y) :
    (splitSum q fun _ b q' => splitSum q' fun _ v c =>
      ((shiftedSign (a.comp b)).negOnePow : ℤ) •
        blockTerm A a ((b.cons (muArrow A v)).comp c) d) = 0 := by
  let L : Q.Hom B C →ₗ[K] TensorAlgebra K (Arrows Q) :=
    LinearMap.mulRight K (pathWord d) ∘ₗ LinearMap.mulLeft K (pathWord a) ∘ₗ letter Q B C
  have h : ∀ D (b : Path B D) E (v : Path D E) (c : Path E C),
      ((shiftedSign (a.comp b)).negOnePow : ℤ) •
          blockTerm A a ((b.cons (muArrow A v)).comp c) d =
        L.toAddMonoidHom (((shiftedSign b).negOnePow : ℤ) •
          A.μ ((b.cons (muArrow A v)).comp c)) := fun D b E v c => by
    rw [blockTerm, negOnePow_smul_smul, shiftedSign_comp, map_zsmul,
      negOnePow_eq_of_even (j := shiftedSign b) ⟨shiftedSign a, by ring⟩]
    rfl
  simp only [h, ← splitSum_map, relation_splitSum, map_zero]

/-- Blocks nested in a block that wraps round add up to zero. -/
theorem wrapTerm_nested (A : AInfinityCategory Q) {X B Z : Q.Obj} (U : Path X B) (V : Path B Z)
    (x : Path Z X) (h : U.length ≠ 0) :
    (splitSum x fun _ e r => splitSum r fun _ v y =>
        ((shiftedSign (U.comp (V.comp e))).negOnePow : ℤ) •
          wrapTerm A ((e.cons (muArrow A v)).comp y) U V) +
      (splitSum x fun _ x₂ x₁ => splitSum U fun _ u c => if u.length = 0 then 0 else
        ((shiftedSign x₁ * shiftedSign (u.comp (c.comp (V.comp x₂)))).negOnePow : ℤ) •
          wrapTerm A x₂ ((Path.nil.cons (muArrow A (x₁.comp u))).comp c) V) +
      (splitSum U fun _ u r => splitSum r fun _ v c => if u.length = 0 then 0 else
        ((shiftedSign u).negOnePow : ℤ) •
          wrapTerm A x ((u.cons (muArrow A v)).comp c) V) = 0 := by
  let C := shiftedSign x * shiftedSign (U.comp V)
  let L : Q.Hom Z B →ₗ[K] TensorAlgebra K (Arrows Q) :=
    LinearMap.mulRight K (pathWord V) ∘ₗ letter Q Z B
  have hpos : ∀ {D E : Q.Obj} (u : Path X D) (e : D ⟶ E) (c : Path E B),
      ((u.cons e).comp c).length ≠ 0 := fun u e c => by
    rw [Path.length_comp, Path.length_cons]; omega
  have h₁ : ∀ D (e : Path Z D) E (v : Path D E) (y : Path E X),
      ((shiftedSign (U.comp (V.comp e))).negOnePow : ℤ) •
          wrapTerm A ((e.cons (muArrow A v)).comp y) U V =
        (C.negOnePow : ℤ) • L.toAddMonoidHom (((shiftedSign e).negOnePow : ℤ) •
          A.μ ((e.cons (muArrow A v)).comp (y.comp U))) ∨ e.comp (v.comp y) ≠ x := by
    intro D e E v y
    refine or_iff_not_imp_right.2 fun hx => ?_
    rw [not_not] at hx
    subst hx
    rw [wrapTerm_of_pos A _ U V h, map_zsmul, negOnePow_smul_smul, negOnePow_smul_smul,
      Path.comp_assoc]
    refine congrArg (· • _) (negOnePow_eq_of_even ?_)
    simp only [C, shiftedSign_comp, shiftedSign_muArrow]
    exact ⟨shiftedSign U + shiftedSign V, by ring⟩
  have h₂ : ∀ D (x₂ : Path Z D) (x₁ : Path D X) E (u : Path X E) (c : Path E B),
      x₂.comp x₁ = x → u.comp c = U →
      ((shiftedSign x₁ * shiftedSign (u.comp (c.comp (V.comp x₂)))).negOnePow : ℤ) •
          wrapTerm A x₂ ((Path.nil.cons (muArrow A (x₁.comp u))).comp c) V =
        (C.negOnePow : ℤ) • L.toAddMonoidHom (((shiftedSign x₂).negOnePow : ℤ) •
          A.μ ((x₂.cons (muArrow A (x₁.comp u))).comp c)) := by
    intro D x₂ x₁ E u c hx hU
    subst hx hU
    rw [wrapTerm_of_pos A x₂ _ V (by rw [Path.length_comp, Path.length_cons]; omega),
      map_zsmul, negOnePow_smul_smul, negOnePow_smul_smul, ← Path.comp_assoc x₂]
    refine congrArg (· • _) (negOnePow_eq_of_even ?_)
    simp only [C, shiftedSign_comp, shiftedSign_muArrow,
      show ∀ Z : Q.Obj, shiftedSign (Path.nil : Path Z Z) = 0 from fun _ => rfl]
    exact ⟨shiftedSign x₁ * shiftedSign x₂, by ring⟩
  have h₃ : ∀ D (u : Path X D) E (v : Path D E) (c : Path E B), u.comp (v.comp c) = U →
      ((shiftedSign u).negOnePow : ℤ) • wrapTerm A x ((u.cons (muArrow A v)).comp c) V =
        (C.negOnePow : ℤ) • L.toAddMonoidHom (((shiftedSign (x.comp u)).negOnePow : ℤ) •
          A.μ (((x.comp u).cons (muArrow A v)).comp c)) := by
    intro D u E v c hU
    subst hU
    rw [wrapTerm_of_pos A x _ V (hpos u _ c), map_zsmul, negOnePow_smul_smul,
      negOnePow_smul_smul, ← Path.comp_assoc, Path.comp_cons]
    refine congrArg (· • _) (negOnePow_eq_of_even ?_)
    simp only [C, shiftedSign_comp, shiftedSign_muArrow]
    exact ⟨0, by ring⟩
  have hrel : (C.negOnePow : ℤ) • L.toAddMonoidHom
      (splitSum (x.comp U) fun D a r => splitSum r fun E b c =>
        ((shiftedSign a).negOnePow : ℤ) • A.μ ((a.cons (muArrow A b)).comp c)) = 0 := by
    rw [relation_splitSum, map_zero, smul_zero]
  refine Eq.trans ?_ hrel
  simp only [splitSum_comp, splitSum_add, ite_splitSum, map_add, smul_add, splitSum_map]
  simp only [← DistribSMul.toAddMonoidHom_apply (TensorAlgebra K (Arrows Q)) (C.negOnePow : ℤ),
    splitSum_map]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine splitSum_congr_mem x fun D e r hx => splitSum_congr_mem r fun E v y hr => ?_
    exact (h₁ D e E v y).resolve_right (not_not.2 (by rw [hr, hx]))
  · refine splitSum_congr_mem x fun D x₂ x₁ hx => splitSum_congr_mem U fun E u c hU => ?_
    split_ifs
    · simp only [map_zero]
    · exact h₂ D x₂ x₁ E u c hx hU
  · refine splitSum_congr_mem U fun D u r hU => splitSum_congr_mem r fun E v c hr => ?_
    split_ifs
    · simp only [map_zero]
    · exact h₃ D u E v c (by rw [hr, hU])

/-- The boundary of a path that begins with a marked arrow. -/
theorem boundary_nil_cons_comp (A : AInfinityCategory Q) {X W : Q.Obj} (e : X ⟶ W)
    (V : Path W X) :
    boundary A ((Path.nil.cons e).comp V) =
      (splitSum V fun _ a r => splitSum r fun _ b c =>
          blockTerm A ((Path.nil.cons e).comp a) b c) +
       splitSum V fun _ c r => splitSum r fun _ V' y =>
          wrapTerm A y ((Path.nil.cons e).comp c) V' := by
  have h₀ : ∀ {M : Type u} [AddCommGroup M] (F : ∀ U, Path X U → Path U X → M),
      splitSum (Path.nil : Path X X) F = F X .nil .nil := fun F => by
    simp only [splitSum, splits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
  rw [boundary_cons_comp]
  simp only [splitSum, splits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, wrapTerm, Path.length_nil, if_true, List.map_const']
  simp

section Reshape

variable {M : Type*} [AddCommGroup M] {X Y : Q.Obj}

/-- Cutting in two and then cutting each part again, from the left. -/
theorem splitSum_reshape_left (t : Path X Y)
    (F : ∀ B C D E, Path X B → Path B C → Path C D → Path D E → Path E Y → M) :
    (splitSum t fun D u r => splitSum r fun E v x => splitSum u fun B a r' =>
        splitSum r' fun C b c => F B C D E a b c v x) =
      splitSum t fun B a s => splitSum s fun C b s₂ => splitSum s₂ fun D c r =>
        splitSum r fun E v x => F B C D E a b c v x := by
  have h : ∀ D (u : Path X D) (r : Path D Y),
      (splitSum r fun E v x => splitSum u fun B a r' =>
        splitSum r' fun C b c => F B C D E a b c v x) =
      splitSum u fun B a r' => splitSum r' fun C b c => splitSum r fun E v x =>
        F B C D E a b c v x := fun D u r => by
    rw [splitSum_comm]
    exact splitSum_congr u fun B a r' => splitSum_comm r r' _
  rw [splitSum_congr t h, splitSum_assoc t fun B D a r' r => splitSum r' fun C b c =>
    splitSum r fun E v x => F B C D E a b c v x]
  exact splitSum_congr t fun B a s => splitSum_assoc s fun C D b c r =>
    splitSum r fun E v x => F B C D E a b c v x

/-- Cutting in two and then regrouping the three middle pieces. -/
theorem splitSum_reshape_middle (t : Path X Y)
    (F : ∀ B D E C, Path X B → Path B D → Path D E → Path E C → Path C Y → M) :
    (splitSum t fun D u r => splitSum r fun E v x => splitSum u fun B a b =>
        splitSum x fun C c d => F B D E C a b v c d) =
      splitSum t fun B a s => splitSum s fun C q d => splitSum q fun D b q' =>
        splitSum q' fun E v c => F B D E C a b v c d := by
  rw [splitSum_congr t fun D u r => splitSum_comm r u _,
    splitSum_assoc t fun B D a b r => splitSum r fun E v x => splitSum x fun C c d =>
      F B D E C a b v c d]
  refine splitSum_congr t fun B a s => ?_
  rw [splitSum_congr s fun D b r => (splitSum_assoc r fun E C v c d => F B D E C a b v c d).symm]
  exact (splitSum_assoc s fun D C b q' d => splitSum q' fun E v c => F B D E C a b v c d).symm

/-- Cutting the first piece after the last. -/
theorem splitSum_reshape_last_first (t : Path X Y)
    (F : ∀ B D E C, Path X B → Path B D → Path D E → Path E C → Path C Y → M) :
    (splitSum t fun D u r => splitSum r fun E v x => splitSum x fun C c y =>
        splitSum u fun B U a => F B D E C U a v c y) =
      splitSum t fun B U s => splitSum s fun D a r => splitSum r fun E v x =>
        splitSum x fun C c y => F B D E C U a v c y := by
  rw [splitSum_congr t fun D u r => (splitSum_congr r fun E v x => splitSum_comm x u _).trans
      (splitSum_comm r u _)]
  exact splitSum_assoc t fun B D U a r => splitSum r fun E v x => splitSum x fun C c y =>
    F B D E C U a v c y

/-- Cutting twice from the right and twice again in the middle. -/
theorem splitSum_reshape_right (t : Path X Y)
    (F : ∀ B C D E, Path X B → Path B C → Path C D → Path D E → Path E Y → M) :
    (splitSum t fun E P x => splitSum P fun B U V => splitSum V fun C a r =>
        splitSum r fun D b c => F B C D E U a b c x) =
      splitSum t fun B U s => splitSum s fun C a s₂ => splitSum s₂ fun D b s₃ =>
        splitSum s₃ fun E c x => F B C D E U a b c x := by
  rw [splitSum_assoc t fun B E U V x => splitSum V fun C a r =>
    splitSum r fun D b c => F B C D E U a b c x]
  refine splitSum_congr t fun B U s => ?_
  rw [splitSum_assoc s fun C E a r x => splitSum r fun D b c => F B C D E U a b c x]
  exact splitSum_congr s fun C a s₂ => splitSum_assoc s₂ fun D E b c x => F B C D E U a b c x

/-- Cutting the first of three pieces from the right. -/
theorem splitSum_reshape_before (t : Path X Y)
    (F : ∀ B C D E, Path X B → Path B C → Path C D → Path D E → Path E Y → M) :
    (splitSum t fun D u r => splitSum r fun E v x => splitSum u fun B U s =>
        splitSum s fun C V e => F B C D E U V e v x) =
      splitSum t fun B U w => splitSum w fun C V x' => splitSum x' fun D e r =>
        splitSum r fun E v x => F B C D E U V e v x :=
  splitSum_reshape_left t F

/-- Cutting the first and the last of three pieces. -/
theorem splitSum_reshape_outer (t : Path X Y)
    (F : ∀ B C D E, Path X B → Path B C → Path C D → Path D E → Path E Y → M) :
    (splitSum t fun C u s => splitSum s fun D V x => splitSum x fun E x₂ x₁ =>
        splitSum u fun B U c => F B C D E U c V x₂ x₁) =
      splitSum t fun B U w => splitSum w fun C c s => splitSum s fun D V x =>
        splitSum x fun E x₂ x₁ => F B C D E U c V x₂ x₁ :=
  splitSum_reshape_last_first t fun B C D E U c V x₂ x₁ => F B C D E U c V x₂ x₁

end Reshape

/-- A path that begins with a non-empty path is non-empty. -/
theorem length_comp_ne_zero {X Y Z : Q.Obj} {u : Path X Z} {a : Path X Y} {b : Path Y Z}
    (h : a.comp b = u) (ha : a.length ≠ 0) : u.length ≠ 0 := by
  rw [← h, Path.length_comp]
  omega

/-- The boundary squares to zero. -/
theorem boundaryMap_boundary (A : AInfinityCategory Q) {X : Q.Obj} (t : Path X X) :
    boundaryMap A (boundary A t) = 0 := by
  have hN : ∀ Z W (u : Path X Z) (v : Path Z W) (x : Path W X),
      boundaryMap A (if u.length = 0 then 0 else blockTerm A u v x) =
        ((splitSum u fun B a r => splitSum r fun C b c => if a.length = 0 then 0 else
            ((shiftedSign u).negOnePow : ℤ) •
              blockTerm A a b ((c.cons (muArrow A v)).comp x)) +
         (splitSum u fun B a b => splitSum x fun C c d => if a.length = 0 then 0 else
            ((shiftedSign u).negOnePow : ℤ) •
              blockTerm A a ((b.cons (muArrow A v)).comp c) d) +
         (splitSum x fun B a r => splitSum r fun C b c => if u.length = 0 then 0 else
            ((shiftedSign u).negOnePow : ℤ) •
              blockTerm A ((u.cons (muArrow A v)).comp a) b c)) +
        ((splitSum u fun B U r => splitSum r fun C V y => if U.length = 0 then 0 else
            ((shiftedSign u).negOnePow : ℤ) •
              wrapTerm A ((y.cons (muArrow A v)).comp x) U V) +
         (splitSum x fun B c y => splitSum u fun C U a => if U.length = 0 then 0 else
            ((shiftedSign u).negOnePow : ℤ) •
              wrapTerm A y U ((a.cons (muArrow A v)).comp c)) +
         (splitSum x fun B c r => splitSum r fun C V y => if u.length = 0 then 0 else
            ((shiftedSign u).negOnePow : ℤ) •
              wrapTerm A y ((u.cons (muArrow A v)).comp c) V)) := by
    intro Z W u v x
    by_cases hu : u.length = 0
    · have hz : ∀ {B : Q.Obj} (a : Path X B) (b : Path B Z), a.comp b = u → a.length = 0 :=
        fun a b h => by_contra fun ha => length_comp_ne_zero h ha hu
      rw [if_pos hu, map_zero]
      refine Eq.symm ?_
      rw [splitSum_congr_mem u fun B a b h => (splitSum_congr b fun C _ _ => if_pos (hz a b h)),
        splitSum_congr_mem u fun B a b h => (splitSum_congr x fun C _ _ => if_pos (hz a b h)),
        splitSum_congr_mem u fun B a b h => (splitSum_congr b fun C _ _ => if_pos (hz a b h)),
        splitSum_congr x fun B c y => splitSum_congr_mem u fun C U a h => if_pos (hz U a h)]
      simp only [if_pos hu, splitSum_zero, add_zero]
    · rw [if_neg hu, blockTerm_eq, map_zsmul,
        boundaryMap_pathWord A _ (by rw [Path.length_comp, Path.length_cons]; omega),
        boundary_cons_comp]
      change DistribSMul.toAddMonoidHom _ ((shiftedSign u).negOnePow : ℤ) _ = _
      simp only [map_add, splitSum_map, DistribSMul.toAddMonoidHom_apply, smul_ite, smul_zero,
        if_neg hu]
      congr 2
      · congr 1
        · refine splitSum_congr u fun B U r => splitSum_congr r fun C V y => ?_
          split_ifs with h
          · rw [wrapTerm, if_pos h, smul_zero]
          · rfl
        · refine splitSum_congr x fun B c y => splitSum_congr u fun C U a => ?_
          split_ifs with h
          · rw [wrapTerm, if_pos h, smul_zero]
          · rfl
  have hW : ∀ Z W (x : Path Z X) (U : Path X W) (V : Path W Z),
      boundaryMap A (wrapTerm A x U V) =
        (splitSum V fun B a r => splitSum r fun C b c => if U.length = 0 then 0 else
          ((shiftedSign x * shiftedSign (U.comp (a.comp (b.comp c)))).negOnePow : ℤ) •
            blockTerm A ((Path.nil.cons (muArrow A (x.comp U))).comp a) b c) +
        splitSum V fun B c r => splitSum r fun C V' y => if U.length = 0 then 0 else
          ((shiftedSign x * shiftedSign (U.comp (c.comp (V'.comp y)))).negOnePow : ℤ) •
            wrapTerm A y ((Path.nil.cons (muArrow A (x.comp U))).comp c) V' := by
    intro Z W x U V
    rw [wrapTerm_eq]
    by_cases hU : U.length = 0
    · simp only [if_pos hU, map_zero, splitSum_zero, add_zero]
    · simp only [if_neg hU]
      rw [map_zsmul,
        boundaryMap_pathWord A _ (by rw [Path.length_comp, Path.length_cons]; omega),
        boundary_nil_cons_comp]
      change DistribSMul.toAddMonoidHom _ _ _ = _
      simp only [map_add, splitSum_map, DistribSMul.toAddMonoidHom_apply]
      congr 1 <;>
        exact splitSum_congr_mem V fun B a r ha => splitSum_congr_mem r fun C b c hb => by
          rw [hb, ha]
  rw [boundary_eq, map_add]
  change (boundaryMap A).toAddMonoidHom _ + (boundaryMap A).toAddMonoidHom _ = 0
  simp only [splitSum_map, LinearMap.toAddMonoidHom_coe, hN, hW, splitSum_add]
  -- two disjoint blocks that avoid the first arrow
  have c₁ : (splitSum t fun Z u r => splitSum r fun W v x => splitSum u fun B a r' =>
        splitSum r' fun C b c => if a.length = 0 then 0 else
          ((shiftedSign u).negOnePow : ℤ) •
            blockTerm A a b ((c.cons (muArrow A v)).comp x)) +
      (splitSum t fun Z u r => splitSum r fun W v x => splitSum x fun B a r' =>
        splitSum r' fun C b c => if u.length = 0 then 0 else
          ((shiftedSign u).negOnePow : ℤ) •
            blockTerm A ((u.cons (muArrow A v)).comp a) b c) = 0 := by
    rw [splitSum_congr t fun Z u r => splitSum_congr r fun W v x => splitSum_congr_mem u
        fun B a r' h₁ => splitSum_congr_mem r' fun C b c h₂ =>
          show _ = if a.length = 0 then 0 else
            ((shiftedSign (a.comp (b.comp c))).negOnePow : ℤ) •
              blockTerm A a b ((c.cons (muArrow A v)).comp x) by rw [h₂, h₁],
      splitSum_reshape_left t fun B C D E a b c v x => if a.length = 0 then 0 else
          ((shiftedSign (a.comp (b.comp c))).negOnePow : ℤ) •
            blockTerm A a b ((c.cons (muArrow A v)).comp x)]
    simp only [← splitSum_add]
    refine (splitSum_congr t fun B a s => ?_).trans (splitSum_zero t)
    refine (splitSum_congr s fun C b s₂ => ?_).trans (splitSum_zero s)
    refine (splitSum_congr s₂ fun D c r => ?_).trans (splitSum_zero s₂)
    refine (splitSum_congr r fun E v x => ?_).trans (splitSum_zero r)
    split_ifs
    · rw [add_zero]
    · exact blockTerm_cancel A a b c v x
  have c₂ : (splitSum t fun Z u r => splitSum r fun W v x => splitSum u fun B a b =>
      splitSum x fun C c d => if a.length = 0 then 0 else
        ((shiftedSign u).negOnePow : ℤ) •
          blockTerm A a ((b.cons (muArrow A v)).comp c) d) = 0 := by
    rw [splitSum_congr t fun Z u r => splitSum_congr r fun W v x => splitSum_congr_mem u
        fun B a b h => splitSum_congr x fun C c d =>
          show _ = if a.length = 0 then 0 else ((shiftedSign (a.comp b)).negOnePow : ℤ) •
              blockTerm A a ((b.cons (muArrow A v)).comp c) d by rw [h],
      splitSum_reshape_middle t fun B D E C a b v c d => if a.length = 0 then 0 else
        ((shiftedSign (a.comp b)).negOnePow : ℤ) •
          blockTerm A a ((b.cons (muArrow A v)).comp c) d]
    refine (splitSum_congr t fun B a s => ?_).trans (splitSum_zero t)
    refine (splitSum_congr s fun C q d => ?_).trans (splitSum_zero s)
    simp only [← ite_splitSum]
    split_ifs
    · rfl
    · exact blockTerm_nested A a q d
  -- a block inside, and a block that runs past the end
  have c₃ : (splitSum t fun Z u r => splitSum r fun W v x => splitSum x fun B c y =>
        splitSum u fun C U a => if U.length = 0 then 0 else
          ((shiftedSign u).negOnePow : ℤ) •
            wrapTerm A y U ((a.cons (muArrow A v)).comp c)) +
      (splitSum t fun Z P x => splitSum P fun W U V => splitSum V fun B a r =>
        splitSum r fun C b c => if U.length = 0 then 0 else
          ((shiftedSign x * shiftedSign (U.comp (a.comp (b.comp c)))).negOnePow : ℤ) •
            blockTerm A ((Path.nil.cons (muArrow A (x.comp U))).comp a) b c) = 0 := by
    rw [splitSum_congr t fun Z u r => splitSum_congr r fun W v x => splitSum_congr x
        fun B c y => splitSum_congr_mem u fun C U a h =>
          show _ = if U.length = 0 then 0 else ((shiftedSign (U.comp a)).negOnePow : ℤ) •
              wrapTerm A y U ((a.cons (muArrow A v)).comp c) by rw [h],
      splitSum_reshape_last_first t fun B D E C U a v c y => if U.length = 0 then 0 else
          ((shiftedSign (U.comp a)).negOnePow : ℤ) •
            wrapTerm A y U ((a.cons (muArrow A v)).comp c),
      splitSum_reshape_right t fun B C D E U a b c x => if U.length = 0 then 0 else
          ((shiftedSign x * shiftedSign (U.comp (a.comp (b.comp c)))).negOnePow : ℤ) •
            blockTerm A ((Path.nil.cons (muArrow A (x.comp U))).comp a) b c]
    simp only [← splitSum_add]
    refine (splitSum_congr t fun B U s => ?_).trans (splitSum_zero t)
    refine (splitSum_congr s fun C a s₂ => ?_).trans (splitSum_zero s)
    refine (splitSum_congr s₂ fun D v s₃ => ?_).trans (splitSum_zero s₂)
    refine (splitSum_congr s₃ fun E c x => ?_).trans (splitSum_zero s₃)
    split_ifs with h
    · rw [add_zero]
    · exact wrapTerm_cancel A U a v c x h
  -- nested blocks that run past the end
  have c₄ : (splitSum t fun Z u r => splitSum r fun W v x => splitSum u fun B U r' =>
        splitSum r' fun C V y => if U.length = 0 then 0 else
          ((shiftedSign u).negOnePow : ℤ) •
            wrapTerm A ((y.cons (muArrow A v)).comp x) U V) +
      (splitSum t fun Z P x => splitSum P fun W U V => splitSum V fun B c r =>
        splitSum r fun C V' y => if U.length = 0 then 0 else
          ((shiftedSign x * shiftedSign (U.comp (c.comp (V'.comp y)))).negOnePow : ℤ) •
            wrapTerm A y ((Path.nil.cons (muArrow A (x.comp U))).comp c) V') +
      (splitSum t fun Z u r => splitSum r fun W v x => splitSum x fun B c r' =>
        splitSum r' fun C V y => if u.length = 0 then 0 else
          ((shiftedSign u).negOnePow : ℤ) •
            wrapTerm A y ((u.cons (muArrow A v)).comp c) V) = 0 := by
    rw [splitSum_congr t fun Z u r => splitSum_congr r fun W v x => splitSum_congr_mem u
        fun B U r' h₁ => splitSum_congr_mem r' fun C V y h₂ =>
          show _ = if U.length = 0 then 0 else
            ((shiftedSign (U.comp (V.comp y))).negOnePow : ℤ) •
              wrapTerm A ((y.cons (muArrow A v)).comp x) U V by rw [h₂, h₁],
      splitSum_reshape_before t fun B C D E U V e v x => if U.length = 0 then 0 else
          ((shiftedSign (U.comp (V.comp e))).negOnePow : ℤ) •
            wrapTerm A ((e.cons (muArrow A v)).comp x) U V,
      splitSum_reshape_right t fun B C D E U c V y x => if U.length = 0 then 0 else
          ((shiftedSign x * shiftedSign (U.comp (c.comp (V.comp y)))).negOnePow : ℤ) •
            wrapTerm A y ((Path.nil.cons (muArrow A (x.comp U))).comp c) V,
      ← splitSum_reshape_outer t fun B C D E U c V y x => if U.length = 0 then 0 else
          ((shiftedSign x * shiftedSign (U.comp (c.comp (V.comp y)))).negOnePow : ℤ) •
            wrapTerm A y ((Path.nil.cons (muArrow A (x.comp U))).comp c) V,
      ← splitSum_reshape_left t fun B C D E u v c V y => if u.length = 0 then 0 else
          ((shiftedSign u).negOnePow : ℤ) •
            wrapTerm A y ((u.cons (muArrow A v)).comp c) V]
    simp only [← splitSum_add]
    refine (splitSum_congr t fun B U s => ?_).trans (splitSum_zero t)
    refine (splitSum_congr s fun C V x => ?_).trans (splitSum_zero s)
    rw [splitSum_add]
    by_cases h : U.length = 0
    · rw [splitSum_congr x fun D x₂ x₁ => splitSum_congr_mem U fun E u c hU =>
          if_pos (by_contra fun hu => length_comp_ne_zero hU hu h),
        splitSum_congr_mem U fun D u r hU => splitSum_congr r fun E v c =>
          if_pos (by_contra fun hu => length_comp_ne_zero hU hu h)]
      simp only [if_pos h, splitSum_zero, add_zero]
    · simp only [if_neg h]
      exact wrapTerm_nested A U V x h
  have h := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) c₁ c₂) c₃) c₄
  simp only [add_zero] at h
  refine Eq.trans ?_ h
  abel


/-- The Hochschild chains of homological degree `m`: combinations of non-empty closed paths `t`
with `length t - 1 - pathDeg t = m`, the grading of `Q` being cohomological. -/
def hochschildChains (Q : GradedLinearQuiver.{w, u} K) (m : ℤ) :
    Submodule K (TensorAlgebra K (Arrows Q)) :=
  Submodule.span K {w | ∃ (X : Q.Obj) (t : Path X X),
    t.length ≠ 0 ∧ (t.length : ℤ) - 1 - pathDeg t = m ∧ w = pathWord t}

theorem splitSum_mem {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (S : Submodule R M)
    {X Y : Q.Obj} (t : Path X Y) {F : ∀ U, Path X U → Path U Y → M}
    (h : ∀ U a b, a.comp b = t → F U a b ∈ S) : splitSum t F ∈ S := by
  classical
  rw [splitSum_congr_mem t (F := F) (G := fun U a b => if F U a b ∈ S then F U a b else 0)
    fun U a b hab => (if_pos (h U a b hab)).symm]
  refine list_sum_mem fun y hy => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
  dsimp only
  split_ifs with hs
  · exact hs
  · exact zero_mem S

/-- The boundary of a closed path has degree one less than the path. -/
theorem boundary_mem (A : AInfinityCategory Q) {X : Q.Obj} (t : Path X X) {m : ℤ}
    (ht : (t.length : ℤ) - 1 - pathDeg t = m) :
    boundary A t ∈ hochschildChains Q (m - 1) := by
  rw [boundary_eq]
  refine add_mem (splitSum_mem _ t fun Z u r h₁ => splitSum_mem _ r fun W v x h₂ => ?_)
    (splitSum_mem _ t fun Z P x h₁ => splitSum_mem _ P fun W u v h₂ => ?_)
  · split_ifs
    · exact zero_mem _
    · rw [blockTerm_eq]
      refine zsmul_mem ?_ _
      refine Submodule.subset_span ⟨X, (u.cons (muArrow A v)).comp x, ?_, ?_, rfl⟩
      · rw [Path.length_comp, Path.length_cons]; omega
      · rw [← ht, ← h₁, ← h₂]
        simp only [Path.length_comp, Path.length_cons, pathDeg_comp, pathDeg, Nat.cast_add,
          Nat.cast_one]
        ring
  · rw [wrapTerm_eq]
    split_ifs
    · exact zero_mem _
    · refine zsmul_mem ?_ _
      refine Submodule.subset_span ⟨Z, (Path.nil.cons (muArrow A (x.comp u))).comp v, ?_, ?_, rfl⟩
      · rw [Path.length_comp, Path.length_cons]; omega
      · rw [← ht, ← h₁, ← h₂]
        simp only [Path.length_comp, Path.length_cons, Path.length_nil, pathDeg_comp, pathDeg,
          Nat.cast_add, Nat.cast_one, Nat.cast_zero]
        ring

/-- The boundary lowers the degree of chains by one. -/
theorem boundaryMap_mem (A : AInfinityCategory Q) (m : ℤ) :
    ∀ c ∈ hochschildChains Q (m + 1), boundaryMap A c ∈ hochschildChains Q m := by
  intro c hc
  induction hc using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨X, t, hn, ht, rfl⟩ := hw
    rw [boundaryMap_pathWord A t hn]
    simpa using boundary_mem A t ht
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- The boundary map squares to zero on chains. -/
theorem boundaryMap_boundaryMap (A : AInfinityCategory Q) {m : ℤ} :
    ∀ c ∈ hochschildChains Q m, boundaryMap A (boundaryMap A c) = 0 := by
  intro c hc
  induction hc using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨X, t, hn, -, rfl⟩ := hw
    rw [boundaryMap_pathWord A t hn, boundaryMap_boundary]
  | zero => simp only [map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, map_smul, ha, smul_zero]

/-- The Hochschild chain complex `CH_*(A)` of an A∞ category.  It is spanned by the tensors of
closed composable sequences `a₀, a₁, …, aₙ` of morphisms, `n ≥ 0`, in homological degree `n`
more than the sum of their homological degrees (these are minus the degrees in `Q`).  Its
differential applies the operations to blocks of cyclically consecutive entries, where a block
containing `a₀` may run past the end; with `|a|'` the degree in the suspension, a block after
`a₀, …, aᵢ₋₁` has sign `(-1)^(|a₀|' + ⋯ + |aᵢ₋₁|')` and a block running past the end has the sign
of moving its final entries to the front.

See more: costello-tcft-calabi-yau p.44
See more: costello-tcft-calabi-yau p.45
Convention: the source writes the complex for dg categories with unspecified signs and says that an explicit complex exists for A∞ categories; here the higher operations enter in the same way, with Koszul signs for the suspension of all entries, and the complex is not normalised. -/
def hochschildChainComplex (A : AInfinityCategory Q) : ChainComplex (ModuleCat.{max w u} K) ℤ :=
  ChainComplex.of (fun m => ModuleCat.of K (hochschildChains Q m))
    (fun m => ModuleCat.ofHom ((boundaryMap A).restrict (boundaryMap_mem A m)))
    fun _ => ModuleCat.hom_ext (LinearMap.ext fun c =>
      Subtype.ext (boundaryMap_boundaryMap A c.1 c.2))

end

end ChainFactorization

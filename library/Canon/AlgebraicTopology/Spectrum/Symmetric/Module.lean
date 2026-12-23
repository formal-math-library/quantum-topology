import Canon.AlgebraicTopology.Spectrum.Symmetric.Basic
import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelEquivalence
import Mathlib.CategoryTheory.InducedCategory

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial OnePoint Topology

universe u

namespace SymmetricRingSpectrum

def degSum {i : ℕ} (n : Fin i → ℕ) : ℕ :=
  match i, n with
  | 0, _ => 0
  | _ + 1, n => n 0 + degSum fun j => n j.succ

def iterMul (R : SymmetricRingSpectrum.{u}) {i : ℕ} (n : Fin i → ℕ) (k : ℕ)
    (h : degSum n = k) (x : ∀ j, R.R (n j)) : R.R k :=
  match i, n, k, h, x with
  | 0, _, _, h, _ => h ▸ R.ι₀ ((0 : Fin 0 → ℝ) : sphere 0)
  | _ + 1, n, k, h, x => R.μ (n 0) (degSum fun j => n j.succ) k h (x 0)
      (iterMul R (fun j => n j.succ) _ rfl fun j => x j.succ)

def higherUnit (R : SymmetricRingSpectrum.{u}) (m : ℕ) (p : sphere m) : R.R m :=
  match m, p with
  | 0, p => R.ι₀ p
  | m + 1, p => p.elim (R.base (m + 1)) fun v => R.μ m 1 (m + 1) rfl
      (higherUnit R m ((Fin.init v : Fin m → ℝ) : sphere m))
      (R.ι₁ ((fun _ => v (Fin.last m) : Fin 1 → ℝ) : sphere 1))

variable (R : SymmetricRingSpectrum.{u})

@[ext] structure Hom (S : SymmetricRingSpectrum.{u}) where
  f : ∀ n, C(R.R n, S.R n)
  f_base : ∀ n, f n (R.base n) = S.base n
  f_act : ∀ n γ x, f n (R.act n γ x) = S.act n γ (f n x)
  f_μ : ∀ n m k h x y, f k (R.μ n m k h x y) = S.μ n m k h (f n x) (f m y)
  f_ι₀ : ∀ t, f 0 (R.ι₀ t) = S.ι₀ t
  f_ι₁ : ∀ t, f 1 (R.ι₁ t) = S.ι₁ t

instance instCategory : Category.{u} SymmetricRingSpectrum.{u} where
  Hom R S := R.Hom S
  id _ := ⟨fun _ => ContinuousMap.id _, fun _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  comp φ ψ := ⟨fun n => (ψ.f n).comp (φ.f n),
    fun n => (congrArg (ψ.f n) (φ.f_base n)).trans (ψ.f_base n),
    fun n γ x => (congrArg (ψ.f n) (φ.f_act n γ x)).trans (ψ.f_act n γ _),
    fun n m k h x y => (congrArg (ψ.f k) (φ.f_μ n m k h x y)).trans (ψ.f_μ n m k h _ _),
    fun t => (congrArg (ψ.f 0) (φ.f_ι₀ t)).trans (ψ.f_ι₀ t),
    fun t => (congrArg (ψ.f 1) (φ.f_ι₁ t)).trans (ψ.f_ι₁ t)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

structure RightModule where
  M : ℕ → Type u
  [top : ∀ n, TopologicalSpace (M n)]
  cg : ∀ n, CompactlyGeneratedSpace (M n)
  wh : ∀ n (K : CompHaus.{u}) (f : C(K, M n)), IsClosed (Set.range f)
  base : ∀ n, M n
  act : ∀ n, Equiv.Perm (Fin n) →* (M n ≃ₜ M n)
  act_base : ∀ n γ, act n γ (base n) = base n
  α : ∀ n m k, n + m = k → M n → R.R m → M k
  kcont_α : ∀ n m k h, KContinuous.{u} fun p : M n × R.R m => α n m k h p.1 p.2
  α_base_left : ∀ n m k h y, α n m k h (base n) y = base k
  α_base_right : ∀ n m k h x, α n m k h x (R.base m) = base k
  α_equivariant : ∀ n m k (h : n + m = k) γ τ x y, α n m k h (act n γ x) (R.act m τ y) =
    act k ((finCongr h).permCongr (Equiv.Perm.blockSum n m (γ, τ))) (α n m k h x y)
  α_assoc : ∀ n m p x y z, α (n + m) p (n + m + p) rfl (α n m (n + m) rfl x y) z =
    α n (m + p) (n + m + p) (Nat.add_assoc n m p).symm x (R.μ m p (m + p) rfl y z)
  α_unit : ∀ n x, α n 0 n rfl x (R.ι₀ ((0 : Fin 0 → ℝ) : sphere 0)) = x

attribute [instance] RightModule.top

@[ext] structure RightModule.Hom (M N : R.RightModule) where
  f : ∀ n, C(M.M n, N.M n)
  f_base : ∀ n, f n (M.base n) = N.base n
  f_act : ∀ n γ x, f n (M.act n γ x) = N.act n γ (f n x)
  f_α : ∀ n m k h x r, f k (M.α n m k h x r) = N.α n m k h (f n x) r

instance : Category.{u} R.RightModule where
  Hom := RightModule.Hom R
  id _ := ⟨fun _ => ContinuousMap.id _, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  comp φ ψ := ⟨fun n => (ψ.f n).comp (φ.f n),
    fun n => (congrArg (ψ.f n) (φ.f_base n)).trans (ψ.f_base n),
    fun n γ x => (congrArg (ψ.f n) (φ.f_act n γ x)).trans (ψ.f_act n γ _),
    fun n m k h x r => (congrArg (ψ.f k) (φ.f_α n m k h x r)).trans (ψ.f_α n m k h _ r)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def toRightModule : R.RightModule where
  M := R.R
  cg := R.cg
  wh := R.wh
  base := R.base
  act := R.act
  act_base := R.act_base
  α := R.μ
  kcont_α := R.kcont_μ
  α_base_left := R.μ_base_left
  α_base_right := R.μ_base_right
  α_equivariant := R.μ_equivariant
  α_assoc := R.μ_assoc
  α_unit := R.μ_unit_right

def RightModule.toSymmetricSpectrum (M : R.RightModule) : SymmetricSpectrum.{u} where
  X := M.M
  cg := M.cg
  wh := M.wh
  base := M.base
  act := M.act
  act_base := M.act_base
  σ n x t := M.α n 1 (n + 1) rfl x (R.ι₁ t)
  kcont_σ n := ContinuousGeneratedBy.comp (M.kcont_α n 1 (n + 1) rfl)
    (Continuous.continuousGeneratedBy
      (continuous_fst.prodMk (R.ι₁.continuous.comp continuous_snd)))
  σ_base n t := M.α_base_left _ _ _ _ _
  σ_infty n x :=
    (congrArg (M.α n 1 (n + 1) rfl x) R.ι₁_infty).trans (M.α_base_right _ _ _ _ _)
  equivariant n m γ τ x p := by
    have key : ∀ m x p, SymmetricSpectrum.iterStructureMap M.base
        (fun n x t => M.α n 1 (n + 1) rfl x (R.ι₁ t)) n m x p =
          M.α n m (n + m) rfl x (R.higherUnit m p) := by
      intro m
      induction m with
      | zero =>
        intro x p
        induction p using OnePoint.rec with
        | infty => exact ((congrArg (M.α n 0 n rfl x) R.ι₀_infty).trans
            (M.α_base_right _ _ _ _ _)).symm
        | coe a => exact ((congrArg
            (fun a : Fin 0 → ℝ => M.α n 0 n rfl x (R.ι₀ (a : sphere 0)))
            (Subsingleton.elim a 0)).trans (M.α_unit n x)).symm
      | succ m ih =>
        intro x p
        induction p using OnePoint.rec with
        | infty => exact (M.α_base_right _ _ _ _ _).symm
        | coe v => exact (congrArg (fun y => M.α (n + m) 1 (n + m + 1) rfl y
            (R.ι₁ ((fun _ => v (Fin.last m) : Fin 1 → ℝ) : sphere 1)))
              (ih x ((Fin.init v : Fin m → ℝ) : sphere m))).trans (M.α_assoc n m 1 x _ _)
    have hι : ∀ m (τ : Equiv.Perm (Fin m)) (p : sphere m),
        R.higherUnit m (sphereAct m τ p) = R.act m τ (R.higherUnit m p) := by
      have hL (a b : ℕ) (γ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) (j : Fin a) :
          (Equiv.Perm.blockSum a b (γ, τ)).symm (Fin.castAdd b j) = Fin.castAdd b (γ.symm j) := by
        rw [Equiv.symm_apply_eq]
        simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
          MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
          Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
          Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
      have hR (a b : ℕ) (γ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) (j : Fin b) :
          (Equiv.Perm.blockSum a b (γ, τ)).symm (Fin.natAdd a j) = Fin.natAdd a (τ.symm j) := by
        rw [Equiv.symm_apply_eq]
        simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
          MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
          Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
          Equiv.sumCongr_apply, Sum.map_inr, Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
      have act_one (a : ℕ) (y : R.R a) : R.act a 1 y = y := by rw [map_one]; rfl
      have cong (a : ℕ) (ρ : Equiv.Perm (Fin a)) (y : R.R a) :
          R.act a ((finCongr rfl).permCongr ρ) y = R.act a ρ y :=
        congrArg (fun ρ => R.act a ρ y) (Equiv.ext fun _ => rfl)
      have mono (m : ℕ) (s : Set (Equiv.Perm (Fin m)))
          (hs : ∀ τ ∈ s, ∀ p, R.higherUnit m (sphereAct m τ p) = R.act m τ (R.higherUnit m p))
          (htop : Submonoid.closure s = ⊤) (τ : Equiv.Perm (Fin m)) (p : sphere m) :
          R.higherUnit m (sphereAct m τ p) = R.act m τ (R.higherUnit m p) := by
        have hτ : τ ∈ Submonoid.closure s := htop ▸ Submonoid.mem_top τ
        induction hτ using Submonoid.closure_induction generalizing p with
        | mem τ h => exact hs τ h p
        | one => rw [map_one, map_one]; rfl
        | mul τ τ' _ _ h h' =>
          rw [map_mul, map_mul, Homeomorph.mul_apply, Homeomorph.mul_apply, h, h']
      intro m
      induction m with
      | zero => intro τ p; rw [Subsingleton.elim τ 1, map_one, map_one]; rfl
      | succ m ih =>
        have hblock (γ : Equiv.Perm (Fin m)) (p : sphere (m + 1)) :
            R.higherUnit (m + 1) (sphereAct (m + 1) (Equiv.Perm.blockSum m 1 (γ, 1)) p) =
              R.act (m + 1) (Equiv.Perm.blockSum m 1 (γ, 1)) (R.higherUnit (m + 1) p) := by
          induction p using OnePoint.rec with
          | infty => exact (R.act_base _ _).symm
          | coe v =>
            have h1 : (Fin.init fun i => v ((Equiv.Perm.blockSum m 1 (γ, 1)).symm i)) =
                fun i => Fin.init v (γ.symm i) := funext fun i => congrArg v (hL m 1 γ 1 i)
            have h2 : v ((Equiv.Perm.blockSum m 1 (γ, 1)).symm (Fin.last m)) = v (Fin.last m) :=
              congrArg v (hR m 1 γ 1 0)
            show R.μ m 1 (m + 1) rfl (R.higherUnit m
                ((Fin.init fun i => v ((Equiv.Perm.blockSum m 1 (γ, 1)).symm i) : Fin m → ℝ) :
                  sphere m))
                (R.ι₁ ((fun _ => v ((Equiv.Perm.blockSum m 1 (γ, 1)).symm (Fin.last m)) :
                  Fin 1 → ℝ) : sphere 1)) = _
            rw [h1, h2]
            refine ((congrArg (R.μ m 1 (m + 1) rfl _) (act_one 1 _).symm).trans ?_).trans
              (cong _ _ _)
            exact (congrArg (fun y => R.μ m 1 (m + 1) rfl y _)
              (ih γ ((Fin.init v : Fin m → ℝ) : sphere m))).trans (R.μ_equivariant _ _ _ _ _ _ _ _)
        refine mono (m + 1) _ ?_ (Equiv.Perm.mclosure_swap_castSucc_succ m)
        rintro _ ⟨i, rfl⟩ p
        cases m with
        | zero => exact i.elim0
        | succ k =>
          induction i using Fin.lastCases with
          | cast j =>
            have hs : Equiv.swap (Fin.castSucc (Fin.castSucc j)) (Fin.succ (Fin.castSucc j)) =
                Equiv.Perm.blockSum (k + 1) 1 (Equiv.swap j.castSucc j.succ, 1) := by
              refine Equiv.symm_bijective.injective (Equiv.ext fun x => ?_)
              rw [Equiv.symm_swap]
              induction x using Fin.lastCases with
              | last =>
                exact (Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne'
                  (Fin.succ_castSucc j ▸ (Fin.castSucc_lt_last _).ne')).trans
                    (hR (k + 1) 1 _ 1 0).symm
              | cast y =>
                refine ((congrArg (fun z => Equiv.swap _ z y.castSucc) (Fin.succ_castSucc j)).trans
                  ((Fin.castSucc_injective _).swap_apply _ _ _)).trans ?_
                exact (congrArg Fin.castSucc (congrArg (· y) (Equiv.symm_swap _ _).symm)).trans
                  (hL (k + 1) 1 _ 1 y).symm
            beta_reduce; rw [hs]; exact hblock _ p
          | last =>
            beta_reduce
            have val (a b : ℕ) (β : Equiv.Perm (Fin b)) (i : Fin (a + b)) :
                (Equiv.Perm.blockSum a b (1, β) i : ℕ) =
                  if h : (i : ℕ) < a then (i : ℕ) else a + β ⟨i - a, by have := i.isLt; omega⟩ := by
              refine Fin.addCases (fun j => ?_) (fun j => ?_) i
              · simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
                  MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
                  Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply,
                  finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Equiv.Perm.coe_one,
                  Sum.map_inl, id_eq, finSumFinEquiv_apply_left, Fin.val_castAdd, j.isLt, dif_pos]
              · simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
                  MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
                  Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply,
                  finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
                  finSumFinEquiv_apply_right, Fin.val_natAdd, Nat.add_sub_cancel_left, Fin.eta]
                rw [dif_neg (by omega)]
            have hperm : (finCongr (Nat.add_assoc k 1 1).symm).permCongr
                (Equiv.Perm.blockSum k (1 + 1) (1, Equiv.Perm.blockShuffle 1 1)) =
                  Equiv.swap (Fin.last k).castSucc (Fin.last k).succ := by
              have h0 : Equiv.Perm.blockShuffle 1 1 0 = 1 := by decide
              have h1 : Equiv.Perm.blockShuffle 1 1 1 = 0 := by decide
              refine Equiv.ext fun ⟨x, hx⟩ => Fin.ext ?_
              simp only [Equiv.permCongr_apply, finCongr_apply, finCongr_symm, Fin.val_cast, val,
                Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_last, Fin.val_succ]
              obtain hx' | hx' | hx' : x < k ∨ x = k ∨ x = k + 1 := by omega
              · rw [dif_pos hx', if_neg (by omega), if_neg (by omega)]
              · subst x
                rw [dif_neg (by omega), if_pos rfl]
                simp only [Nat.sub_self]
                exact congrArg (k + ·) (congrArg Fin.val h0)
              · subst x
                rw [dif_neg (by omega), if_neg (by omega), if_pos rfl]
                simp only [Nat.add_sub_cancel_left]
                exact congrArg (k + ·) (congrArg Fin.val h1)
            have dec (w : Fin (k + 1 + 1) → ℝ) : R.higherUnit (k + 1 + 1) (w : sphere (k + 1 + 1)) =
                R.μ k (1 + 1) (k + 1 + 1) (Nat.add_assoc k 1 1).symm
                  (R.higherUnit k ((Fin.init (Fin.init w) : Fin k → ℝ) : sphere k))
                  (R.μ 1 1 (1 + 1) rfl
                    (R.ι₁ ((fun _ => w (Fin.last k).castSucc : Fin 1 → ℝ) : sphere 1))
                    (R.ι₁ ((fun _ => w (Fin.last (k + 1)) : Fin 1 → ℝ) : sphere 1))) :=
              R.μ_assoc k 1 1 _ _ _
            induction p using OnePoint.rec with
            | infty => exact (R.act_base _ _).symm
            | coe v =>
              have e1 : Fin.init (Fin.init (Equiv.Perm.coordAct (k + 1 + 1)
                  (Equiv.swap (Fin.last k).castSucc (Fin.last k).succ) v)) =
                    Fin.init (Fin.init v) := funext fun i => congrArg v (by
                rw [Equiv.symm_swap]
                exact Equiv.swap_apply_of_ne_of_ne
                  (fun h => (Fin.castSucc_lt_last i).ne (Fin.castSucc_injective _ h))
                  (Fin.castSucc_lt_last _).ne)
              have e2 : Equiv.Perm.coordAct (k + 1 + 1)
                  (Equiv.swap (Fin.last k).castSucc (Fin.last k).succ) v
                  (Fin.last k).castSucc = v (Fin.last (k + 1)) := by
                show v ((Equiv.swap (Fin.last k).castSucc (Fin.last k).succ).symm _) = _
                rw [Equiv.symm_swap, Equiv.swap_apply_left]; rfl
              have e3 : Equiv.Perm.coordAct (k + 1 + 1)
                  (Equiv.swap (Fin.last k).castSucc (Fin.last k).succ) v
                  (Fin.last (k + 1)) = v (Fin.last k).castSucc := by
                show v ((Equiv.swap (Fin.last k).castSucc (Fin.last k).succ).symm _) = _
                rw [Equiv.symm_swap]; exact congrArg v (Equiv.swap_apply_right _ _)
              refine (dec _).trans ?_
              rw [dec, e1, e2, e3, ← R.μ_central 1 _ _, ← act_one k (R.higherUnit k _),
                R.μ_equivariant, hperm, act_one]
    rw [key, key, hι, M.α_equivariant]
    exact congrArg (fun ρ => M.act (n + m) ρ (M.α n m (n + m) rfl x (R.higherUnit m p)))
      (Equiv.ext fun _ => rfl)

def RightModule.forgetToSpectrum : R.RightModule ⥤ SymmetricSpectrum.{u} where
  obj M := M.toSymmetricSpectrum
  map φ := ⟨φ.f, φ.f_base, φ.f_act, fun n x t => φ.f_α n 1 (n + 1) rfl x (R.ι₁ t)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def forgetToSpectrum : SymmetricRingSpectrum.{u} ⥤ SymmetricSpectrum.{u} where
  obj R := R.toRightModule.toSymmetricSpectrum
  map {R S} φ := ⟨φ.f, φ.f_base, φ.f_act, fun n x t =>
    (φ.f_μ n 1 (n + 1) rfl x (R.ι₁ t)).trans
      (congrArg (S.μ n 1 (n + 1) rfl (φ.f n x)) (φ.f_ι₁ t))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def evaluation (n : ℕ) : R.RightModule ⥤ Type u where
  obj M := M.M n
  map φ := TypeCat.ofHom (φ.f n)
  map_id _ := rfl
  map_comp _ _ := rfl

@[ext] structure SigmaR (R : SymmetricRingSpectrum.{u}) where
  level : ℕ

instance : Category R.SigmaR :=
  inferInstanceAs (Category (InducedCategory (R.RightModule ⥤ Type u)
    fun X : R.SigmaR => R.evaluation X.level))

def KMap (L X : Type u) [TopologicalSpace L] [TopologicalSpace X] : Type u := C(L, X)

instance (L X : Type u) [TopologicalSpace L] [TopologicalSpace X] :
    TopologicalSpace (KMap L X) :=
  @TopologicalSpace.compactlyGenerated.{u} C(L, X) ContinuousMap.compactOpen

instance (L X : Type u) [TopologicalSpace L] [TopologicalSpace X] : FunLike (KMap L X) L X :=
  inferInstanceAs (FunLike C(L, X) L X)

structure FunctionRing (L : Type u) [TopologicalSpace L] [CompactlyGeneratedSpace L] where
  toRing : SymmetricRingSpectrum.{u}
  e : ∀ n, toRing.R n ≃ₜ KMap L (R.R n)
  e_base : ∀ n l, e n (toRing.base n) l = R.base n
  e_act : ∀ n γ x l, e n (toRing.act n γ x) l = R.act n γ (e n x l)
  e_μ : ∀ n m k h x y l, e k (toRing.μ n m k h x y) l = R.μ n m k h (e n x l) (e m y l)
  e_ι₀ : ∀ t l, e 0 (toRing.ι₀ t) l = R.ι₀ t
  e_ι₁ : ∀ t l, e 1 (toRing.ι₁ t) l = R.ι₁ t

end SymmetricRingSpectrum

import Canon.Lemmas.ComplementaryLemmas.SeparateSmash.Smash
import Canon.AlgebraicTopology.Spectrum.SModule.Algebra

/-!
# The smash structure of separately continuous products

The based spaces with the smash product of separate continuity, the sphere `S⁰`, the function
spaces and the powers form an `LSmashStructure` in which every object is an S-module. Unlike the
model of based sets, it sees the topology: a discrete space and a totally disconnected one on the
same set are weakly equivalent without being isomorphic.
-/

open CategoryTheory CategoryTheory.Limits CoordinateFree Opposite Topology

noncomputable section

namespace ComplementaryLemmas.SeparateSmash

/-- The relation that identifies all families with a base point among them, and an added point. -/
def PwRel (j : ℕ) (M : Space) (p q : Option (Fin j → car M)) : Prop :=
  (∀ v ∈ p, ∃ i, v i = pt M) ∧ ∀ v ∈ q, ∃ i, v i = pt M

/-- The set `Mʲ`. -/
def PwPt (j : ℕ) (M : Space) : Type := Quot (PwRel j M)

/-- The base point of `Mʲ`. -/
def pwBase (j : ℕ) (M : Space) : PwPt j M := Quot.mk _ none

/-- The point `v₁ ∧ ⋯ ∧ vⱼ` of `Mʲ`. -/
def pw {j : ℕ} {M : Space} (v : Fin j → car M) : PwPt j M := Quot.mk _ (some v)

/-- `v₁ ∧ ⋯ ∧ vⱼ` is the base point as soon as one `vᵢ` is. -/
theorem pw_eq_base {j : ℕ} {M : Space} (v : Fin j → car M) (i : Fin j) (h : v i = pt M) :
    pw v = pwBase j M :=
  Quot.sound ⟨fun w hw => ⟨i, by rw [← Option.mem_some_iff.1 hw]; exact h⟩, fun _ h => by
    cases h⟩

/-- The function out of `Mʲ` of a function of `j` variables. -/
def pwDesc {j : ℕ} {M : Space} {Z : Type} (z : Z) (g : (Fin j → car M) → Z)
    (h : ∀ v i, v i = pt M → g v = z) : PwPt j M → Z :=
  Quot.lift (fun o => o.elim z g) (by
    have : ∀ p : Option (Fin j → car M), (∀ v ∈ p, ∃ i, v i = pt M) → p.elim z g = z := by
      rintro (_ | v) hp
      · rfl
      · obtain ⟨i, hi⟩ := hp v rfl
        exact h v i hi
    rintro p q ⟨hp, hq⟩
    exact (this p hp).trans (this q hq).symm)

/-- Every point of `Mʲ` is the base point or of the form `v₁ ∧ ⋯ ∧ vⱼ`. -/
theorem PwPt.ind {j : ℕ} {M : Space} {p : PwPt j M → Prop} (h₀ : p (pwBase j M))
    (h : ∀ v, p (pw v)) (x) : p x :=
  Quot.ind (fun y => by cases y; exacts [h₀, h _]) x

/-- The topology of the power: the finest one that is continuous in each variable. -/
instance (j : ℕ) (M : Space) : TopologicalSpace (PwPt j M) :=
  ⨆ p : (Fin j → car M) × Fin j,
    .coinduced (fun x : car M => pw (Function.update p.1 p.2 x)) inferInstance

/-- A map out of `Mʲ` is continuous when it is so in each variable. -/
theorem continuous_pwPt_iff {j : ℕ} {M : Space} {Y : Type} [TopologicalSpace Y]
    {g : PwPt j M → Y} : Continuous g ↔
      ∀ v i, Continuous fun x : car M => g (pw (Function.update v i x)) :=
  (continuous_iSup_dom.trans (forall_congr' fun _ => continuous_coinduced_dom)).trans
    Prod.forall

/-- `v₁ ∧ ⋯ ∧ vⱼ` is continuous in each variable. -/
theorem continuous_pw {j : ℕ} {M : Space} (v : Fin j → car M) (i : Fin j) :
    Continuous fun x : car M => pw (Function.update v i x) :=
  continuous_pwPt_iff.1 continuous_id v i

/-- The power `Mʲ`. -/
abbrev pwObj (j : ℕ) (M : Space) : Space := spc (PwPt j M) (pwBase j M)

/-- The map out of `Mʲ` of a function of `j` variables, continuous in each. -/
def pwDescHom {j : ℕ} {M P : Space} (g : (Fin j → car M) → car P)
    (h : ∀ v i, v i = pt M → g v = pt P)
    (hc : ∀ v i, Continuous fun x : car M => g (Function.update v i x)) : pwObj j M ⟶ P :=
  homMk (pwDesc (pt P) g h) (continuous_pwPt_iff.2 hc) rfl

/-- Maps out of `Mʲ` agree once they agree at all `v₁ ∧ ⋯ ∧ vⱼ`. -/
theorem hom_ext_pw {j : ℕ} {M P : Space} {f g : pwObj j M ⟶ P}
    (h : ∀ v, fn f (pw v) = fn g (pw v)) : f = g :=
  hom_ext (PwPt.ind ((fn_base f).trans (fn_base g).symm) h)

/-- `fʲ : Mʲ → Nʲ`. -/
def pwMap (j : ℕ) {M N : Space} (f : M ⟶ N) : pwObj j M ⟶ pwObj j N :=
  pwDescHom (P := pwObj j N) (fun v => pw fun i => fn f (v i))
    (fun v i h => pw_eq_base _ i (by rw [h, fn_base]))
    fun v i => by
      have : (fun x : car M => (pw fun k => fn f (Function.update v i x k) : PwPt j N)) =
          (fun y => pw (Function.update (fun k => fn f (v k)) i y)) ∘ fn f :=
        funext fun x => congrArg pw (Function.comp_update (fn f) v i x)
      rw [this]
      exact (continuous_pw _ i).comp (continuous_fn f)

/-- The power functor `M ↦ Mʲ`. -/
def power (j : ℕ) : Space ⥤ Space where
  obj := pwObj j
  map := pwMap j
  map_id _ := hom_ext_pw fun _ => rfl
  map_comp _ _ := hom_ext_pw fun _ => rfl

/-- `σ ∈ Σⱼ` acting on `Mʲ` by `v ↦ v ∘ σ`. -/
def powerActApp (j : ℕ) (σ : Equiv.Perm (Fin j)) (M : Space) : pwObj j M ⟶ pwObj j M :=
  pwDescHom (P := pwObj j M) (fun v => pw (v ∘ σ))
    (fun v i h => pw_eq_base _ (σ.symm i) (by simpa using h))
    fun v i => by
      simp only [Function.update_comp_equiv]
      exact continuous_pw _ _

/-- `σ ∈ Σⱼ` acting on `Mʲ`. -/
def powerAct (j : ℕ) (σ : Equiv.Perm (Fin j)) : power j ⟶ power j where
  app := powerActApp j σ
  naturality _ _ _ := hom_ext_pw fun _ => rfl

/-- `M⁰ = S`. -/
def powerZeroIso (M : Space) : pwObj 0 M ≅ sphere where
  hom := pwDescHom (P := sphere) (fun _ => true) (fun _ i => i.elim0) fun _ i => i.elim0
  inv := homMk (N := pwObj 0 M) (fun b : Bool => cond b (pw Fin.elim0) (pwBase 0 M))
    continuous_of_discreteTopology rfl
  hom_inv_id := hom_ext_pw fun v => congrArg pw (Subsingleton.elim _ v)
  inv_hom_id := hom_ext fun b => by cases b <;> rfl

/-- `M¹ = M`. -/
def powerOneIso (M : Space) : pwObj 1 M ≅ M where
  hom := pwDescHom (fun v => v 0) (fun v i h => by rwa [Subsingleton.elim i 0] at h)
    fun v i => by
      rw [Subsingleton.elim i 0]
      simp only [Function.update_self]
      exact continuous_id
  inv := homMk (N := pwObj 1 M) (fun m => pw fun _ => m)
    (by
      have : (fun m : car M => (pw fun _ => m : PwPt 1 M)) =
          fun m => pw (Function.update (fun _ => pt M) 0 m) :=
        funext fun m => congrArg pw (funext fun i => by
          rw [Subsingleton.elim i 0, Function.update_self])
      rw [this]
      exact continuous_pw _ _)
    (pw_eq_base _ 0 rfl)
  hom_inv_id := hom_ext_pw fun v => congrArg pw (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
  inv_hom_id := hom_ext fun _ => rfl

/-- `M^{j+2} ≅ M^{j+1} ∧ M`. -/
def powerSucc (j : ℕ) (M : Space) : pwObj (j + 2) M ≅ smObj (pwObj (j + 1) M) M where
  hom := pwDescHom (P := smObj (pwObj (j + 1) M) M)
    (fun v => sm (M := pwObj (j + 1) M) (pw (Fin.init v)) (v (Fin.last _)))
    (fun v i h => by
      induction i using Fin.lastCases with
      | last => rw [h]; exact sm_pt_right _
      | cast i =>
        rw [pw_eq_base (Fin.init v) i h]
        exact sm_pt_left (M := pwObj (j + 1) M) _)
    fun v i => by
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.init_update_last, Function.update_self]
        exact continuous_sm_right _
      | cast i =>
        simp only [Fin.init_update_castSucc]
        have : ∀ x : car M, Function.update v i.castSucc x (Fin.last _) = v (Fin.last _) :=
          fun x => Function.update_of_ne (Fin.castSucc_ne_last i).symm _ _
        simp only [this]
        exact (continuous_sm_left (M := pwObj (j + 1) M) _).comp (continuous_pw _ _)
  inv := smDescHom (M := pwObj (j + 1) M) (P := pwObj (j + 2) M)
    (fun w m => pwDesc (pwBase (j + 2) M) (fun u => pw (Fin.snoc (α := fun _ => car M) u m))
      (fun u i h => pw_eq_base _ i.castSucc (by rw [Fin.snoc_castSucc]; exact h)) w)
    (fun _ => rfl)
    (PwPt.ind rfl fun u => pw_eq_base _ (Fin.last _) (Fin.snoc_last _ _))
    (fun m => continuous_pwPt_iff.2 fun v i => by
      have : (fun x : car M => (pw (Fin.snoc (α := fun _ => car M) (Function.update v i x) m) :
          PwPt (j + 2) M)) = fun x => pw (Function.update
            (Fin.snoc (α := fun _ => car M) v m) i.castSucc x) :=
        funext fun x => congrArg pw (Fin.snoc_update _ _ _ _)
      exact this ▸ continuous_pw _ _)
    (PwPt.ind continuous_const fun u => by
      have : (fun m : car M => (pw (Fin.snoc (α := fun _ => car M) u m) : PwPt (j + 2) M)) =
          fun m => pw (Function.update (Fin.snoc (α := fun _ => car M) u (pt M)) (Fin.last _) m) :=
        funext fun m => congrArg pw (Fin.update_snoc_last _ _ _).symm
      exact this ▸ continuous_pw _ _)
  hom_inv_id := hom_ext_pw fun v => congrArg pw (Fin.snoc_init_self (α := fun _ => car M) v)
  inv_hom_id := hom_ext_sm (M := pwObj (j + 1) M)
    (PwPt.ind (fun m => (sm_pt_left (M := pwObj (j + 1) M) m).symm)
    fun u m => by
      show sm (M := pwObj (j + 1) M) (pw (Fin.init (Fin.snoc (α := fun _ => car M) u m)))
        (Fin.snoc (α := fun _ => car M) u m (Fin.last _)) = sm (pw u) m
      rw [Fin.init_snoc, Fin.snoc_last])

/-- `M⁰ = S`. -/
def powerZero : power 0 ≅ (Functor.const Space).obj sphere :=
  NatIso.ofComponents powerZeroIso fun _ => hom_ext_pw fun _ => rfl

/-- `M¹ = M`. -/
def powerOne : power 1 ≅ 𝟭 Space := NatIso.ofComponents powerOneIso fun _ => hom_ext_pw fun _ => rfl

/-- `M^{j+2} ≅ M^{j+1} ∧ M` splits off the last factor. -/
theorem fn_powerSucc (j : ℕ) (M : Space) (v : Fin (j + 2) → car M) :
    fn (powerSucc j M).hom (pw v) = sm (M := pwObj (j + 1) M) (pw (Fin.init v)) (v (Fin.last _)) :=
  rfl

/-- `σ` fixing the last factor acts on `M^{j+2} ≅ M^{j+1} ∧ M` as `σ ∧ 1`. -/
theorem powerAct_castSucc' (j : ℕ) (σ : Equiv.Perm (Fin (j + 1))) (M : Space) :
    powerActApp (j + 2) (finSuccEquivLast.symm.permCongr σ.optionCongr) M ≫ (powerSucc j M).hom =
      (powerSucc j M).hom ≫ smMap (powerActApp (j + 1) σ M) (𝟙 M) :=
  hom_ext_pw fun v => by
    show sm (M := pwObj (j + 1) M) (pw (Fin.init (v ∘ _))) (v _) =
      sm (M := pwObj (j + 1) M) (pw (Fin.init v ∘ σ)) (v (Fin.last _))
    rw [BasedSetModel.last_perm]
    exact congrArg (fun u => sm (M := pwObj (j + 1) M) (pw u) (v (Fin.last _)))
      (funext fun i => congrArg v (BasedSetModel.castSucc_perm σ i))

/-- `(0 1)` acts on `M² ≅ M ∧ M` as `τ`. -/
theorem powerAct_swap_zero' (M : Space) :
    powerActApp 2 (Equiv.swap 0 1) M ≫ (powerSucc 0 M).hom ≫ smMap (powerOneIso M).hom (𝟙 M) =
      ((powerSucc 0 M).hom ≫ smMap (powerOneIso M).hom (𝟙 M)) ≫ (braidIso M M).hom :=
  hom_ext_pw fun v => by
    show sm (v (Equiv.swap 0 1 0)) (v (Equiv.swap 0 1 1)) = sm (v 1) (v 0)
    simp

/-- The transposition of the last two factors acts on `M^{j+1} ∧ (M ∧ M)` as `1 ∧ τ`. -/
theorem powerAct_swap_succ' (j : ℕ) (M : Space) :
    powerActApp (j + 3) (Equiv.swap (Fin.last (j + 1)).castSucc (Fin.last (j + 2))) M ≫
        (powerSucc (j + 1) M).hom ≫ smMap (powerSucc j M).hom (𝟙 M) ≫
          (assocIso (pwObj (j + 1) M) M M).hom =
      ((powerSucc (j + 1) M).hom ≫ smMap (powerSucc j M).hom (𝟙 M) ≫
          (assocIso (pwObj (j + 1) M) M M).hom) ≫
        smMap (𝟙 (pwObj (j + 1) M)) (braidIso M M).hom :=
  hom_ext_pw fun v => by
    show sm (M := pwObj (j + 1) M) (N := smObj M M) (pw (Fin.init (Fin.init (v ∘ _))))
        (sm (v _) (v _)) = sm (M := pwObj (j + 1) M) (N := smObj M M)
          (pw (Fin.init (Fin.init v))) (sm (v (Fin.last _)) (v (Fin.last _).castSucc))
    refine congrArg₂ (sm (M := pwObj (j + 1) M) (N := smObj M M))
      (congrArg pw (funext fun i => congrArg v (BasedSetModel.swap_castSucc_castSucc i))) ?_
    simp

/-- The closed symmetric smash structure of based spaces with separately continuous products. -/
def separateSmash : LSmashStructure idMonad where
  smash := smash
  assoc := assocIso
  assoc_naturality_left _ _ _ := hom_ext_sm (SmPt.ind fun _ _ _ => rfl)
  assoc_naturality_middle _ _ _ _ _ := hom_ext_sm (SmPt.ind fun _ _ _ => rfl)
  assoc_naturality_right _ _ _ _ _ := hom_ext_sm (SmPt.ind fun _ _ _ => rfl)
  pentagon _ _ _ _ := hom_ext_sm (SmPt.ind (SmPt.ind fun _ _ _ _ => rfl))
  braid := braidIso
  braid_naturality_left _ _ := hom_ext_sm fun _ _ => rfl
  braid_naturality_right _ _ _ _ := hom_ext_sm fun _ _ => rfl
  hexagon _ _ _ := hom_ext_sm (SmPt.ind fun _ _ _ => rfl)
  sphere := sphere
  unitMap := unitMap
  unitMap_assoc M N := hom_ext_sm (SmPt.ind fun s m n => by
    cases s
    · exact (sm_pt_left n).symm
    · rfl)
  smash_sphere_nontrivial := ⟨BasedSetModel.V0, sm (M := sphere) (N := sphere) true true,
    sm (M := sphere) (N := sphere) false false, fun h : true = false => Bool.noConfusion h⟩
  function := function
  adj := adj
  conjugateEquiv_flip_map := conjugate_flip_map
  power := power
  powerAct := powerAct
  powerAct_one _ := NatTrans.ext (funext fun _ => hom_ext_pw fun _ => rfl)
  powerAct_mul _ _ _ := NatTrans.ext (funext fun _ => hom_ext_pw fun _ => rfl)
  powerSucc_naturality := by
    intros
    exact hom_ext_pw fun _ => rfl
  powerZero := powerZero
  powerOne := powerOne
  powerSucc := powerSucc
  powerAct_castSucc := powerAct_castSucc'
  powerAct_swap_zero := powerAct_swap_zero'
  powerAct_swap_succ := powerAct_swap_succ'

/-- Every based space is an S-module. -/
theorem isSModule (M : Space) : separateSmash.IsSModule M := isIso_unitMapApp M

end ComplementaryLemmas.SeparateSmash

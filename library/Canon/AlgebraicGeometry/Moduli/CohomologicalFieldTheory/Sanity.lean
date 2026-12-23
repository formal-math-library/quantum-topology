import Canon.AlgebraicGeometry.Moduli.CohomologicalFieldTheory
import Canon.RingTheory.Frobenius.Pairing
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

universe u

open CategoryTheory Simplicial Opposite TopCat TensorProduct

noncomputable section

namespace CohomologicalFieldTheory.Sanity

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Degree-zero coboundaries are trivial. -/
theorem singularCoboundaries_zero (X : TopCat.{u}) (F : Type*) [AddCommGroup F] :
    X.singularCoboundaries F 0 = ⊥ := rfl

/-- Zero lies in every subgroup. -/
theorem mem_of_eq_zero {G : Type*} [AddGroup G] {S : AddSubgroup G} {x : G} (h : x = 0) :
    x ∈ S := h ▸ S.zero_mem

/-- A space with at most one point has at most one singular `k`-simplex. -/
instance simplex_subsingleton (X : TopCat.{u}) [Subsingleton X] (k : ℕ) :
    Subsingleton ((toSSet.obj X) _⦋k⦌) :=
  ⟨fun _ _ => (TopCat.toSSetObjEquiv X (op ⦋k⦌)).injective
    (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩

/-- The one-point gluing data: every `M(g, n)` is a point. -/
def pointData : ModularGluingData.{0} where
  space _ _ := TopCat.of PUnit
  relabel _ := 𝟙 _
  glueSep _ _ := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  glueNonsep _ := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  relabel_one _ _ := rfl
  relabel_mul _ _ _ _ := rfl
  relabel_glueSep _ _ _ _ := rfl
  relabel_glueNonsep _ _ := rfl
  glueNonsep_swap _ := rfl
  glueSep_comm _ _ _ _ := rfl
  glueNonsep_glueNonsep _ _ := rfl
  glueSep_glueNonsep _ _ _ _ _ _ := rfl
  glueSep_glueNonsep_cross _ _ _ := rfl
  glueSep_assoc _ _ _ _ _ _ _ _ := rfl

/-- A block permutation sends a label of the first block by the first permutation. -/
theorem blockPerm_symm_castAdd {a b : ℕ} (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b))
    (i : Fin a) :
    (finSumFinEquiv.permCongr (σ.sumCongr τ)).symm (Fin.castAdd b i) =
      Fin.castAdd b (σ.symm i) := by
  rw [Equiv.symm_apply_eq]
  simp

/-- A block permutation sends a label of the second block by the second permutation. -/
theorem blockPerm_symm_natAdd {a b : ℕ} (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b))
    (i : Fin b) :
    (finSumFinEquiv.permCongr (σ.sumCongr τ)).symm (Fin.natAdd a i) =
      Fin.natAdd a (τ.symm i) := by
  rw [Equiv.symm_apply_eq]
  simp

/-- The values of a cyclic permutation of an interval below the top of the interval. -/
theorem val_cycleIcc_of_lt_top {m : ℕ} (i j k : Fin m) (h : k < j) :
    ((Fin.cycleIcc i j k : Fin m) : ℕ) = if (k : ℕ) < i then (k : ℕ) else k + 1 := by
  have : NeZero m := ⟨by have := k.isLt; omega⟩
  split_ifs with hk
  · rw [Fin.cycleIcc_of_lt (Fin.lt_def.2 hk)]
  · rw [Fin.cycleIcc_of_ge_of_lt (Fin.le_def.2 (by omega)) h]
    exact Fin.val_add_one_of_lt' (by have := Fin.lt_def.1 h; have := j.isLt; omega)

/-- Surfaces with a colour in `T` at every labelled point: gluing forgets the colours of the glued
points and puts the labels of the first surface first. -/
def colourData (T : Type) [TopologicalSpace T] : ModularGluingData.{0} where
  space _ n := TopCat.of (Fin n → T)
  relabel σ := TopCat.ofHom ⟨fun x i => x (σ.symm i), by fun_prop⟩
  glueSep {g n g₁ n₁ g₂ n₂} _ h' := TopCat.ofHom
    ⟨fun p i => Fin.append (fun a => p.1 a.castSucc) (fun b => p.2 b.castSucc)
        (Fin.cast h'.symm i), by
      refine continuous_pi fun i => ?_
      generalize Fin.cast h'.symm i = j
      refine j.addCases (fun a => ?_) fun b => ?_
      · simpa [Function.comp_def] using (continuous_apply a.castSucc).comp continuous_fst
      · simpa [Function.comp_def] using (continuous_apply b.castSucc).comp continuous_snd⟩
  glueNonsep _ := TopCat.ofHom ⟨fun x i => x i.castSucc.castSucc, by fun_prop⟩
  relabel_one _ _ := rfl
  relabel_mul _ _ _ _ := rfl
  relabel_glueSep {g n g₁ n₁ g₂ n₂} h h' σ₁ σ₂ := by
    subst h'
    ext p i
    refine i.addCases (fun a => ?_) fun b => ?_
    · simp [blockPerm_symm_castAdd]
      exact congrArg p.1 (blockPerm_symm_castAdd σ₁ (1 : Equiv.Perm (Fin 1)) a)
    · simp [blockPerm_symm_natAdd]
      exact congrArg p.2 (blockPerm_symm_castAdd σ₂ (1 : Equiv.Perm (Fin 1)) b)
  relabel_glueNonsep h σ := by
    ext x i
    exact congrArg x (blockPerm_symm_castAdd σ (1 : Equiv.Perm (Fin 2)) i)
  glueNonsep_swap h := by
    ext x i
    exact congrArg x (Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)))
  glueSep_comm {g n g₁ n₁ g₂ n₂} h h' hc hc' := by
    subst h'
    ext p i
    refine i.addCases (fun a => ?_) fun b => ?_ <;> simp
  glueNonsep_glueNonsep h₁ h₂ := by
    ext x i
    refine congrArg x ((Equiv.symm_apply_eq _).2 ?_)
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Equiv.swap_apply_def]
    simp only [Fin.ext_iff, Fin.val_castSucc]
    have := i.isLt
    split_ifs <;> simp_all <;> omega
  glueSep_glueNonsep {g n g₁ n₁ g₂ n₂ g₁₂ g₂'} h h' hg hg₂ hg' hn := by
    subst hn
    ext p i
    refine i.addCases (fun a => ?_) fun b => ?_ <;>
      simp [Fin.append, Fin.addCases]
    · rfl
    · refine congrArg p.2 ((Equiv.eq_symm_apply _).2 ?_)
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Equiv.swap_apply_def]
      simp only [Fin.ext_iff, Fin.val_castSucc]
      have := b.isLt
      split_ifs <;> simp_all <;> omega
  glueSep_glueNonsep_cross {g g₁₂ g₁ g₂ n₁ n₂} h h' hg := by
    ext p i
    have hc := val_cycleIcc_of_lt_top (⟨n₁, by omega⟩ : Fin (n₁ + n₂ + 2)) ⟨n₁ + n₂, by omega⟩
      i.castSucc.castSucc (Fin.lt_def.2 (by simp))
    rw [Fin.val_castSucc, Fin.val_castSucc] at hc
    dsimp only at hc
    simp [-Fin.cycleIcc_def_le, Equiv.Perm.inv_def, Fin.append, Fin.addCases]
    split_ifs at hc ⊢ <;> first
      | omega
      | (rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [-Fin.cycleIcc_def_le, Fin.ext_iff] <;> omega)
  glueSep_assoc {g n g₁ n₁ g₂ n₂ g₃ n₃ g₁₂ m₁₂ g₂₃ m₂₃} hA hA' hB hB' hC hC' hD hD' := by
    subst hB'
    ext p i
    refine i.addCases (fun a => ?_) fun b => ?_
    · simp [-Fin.cycleIcc_def_le, Equiv.Perm.inv_def, Fin.append, Fin.addCases,
        Homeomorph.prodAssoc, Equiv.swap_apply_def, Fin.ext_iff]
      by_cases ha : (a : ℕ) < n₁
      · simp only [dif_pos ha]
        exact congrArg p.1.1 (Fin.ext (by simp))
      · have hc := val_cycleIcc_of_lt_top (⟨n₂, by omega⟩ : Fin (m₂₃ + 1)) (Fin.last m₂₃)
          (⟨a - n₁, by omega⟩ : Fin m₂₃).castSucc (Fin.castSucc_lt_last _)
        rw [Fin.val_castSucc] at hc
        dsimp only at hc
        rw [if_pos (by omega)] at hc
        have he : (Fin.subNat n₁ (Fin.cast (by omega) (Fin.castAdd n₃ a) : Fin (m₂₃ + n₁))
            (by simp; omega)) = (⟨a - n₁, by omega⟩ : Fin m₂₃) := Fin.ext (by simp)
        simp only [dif_neg ha]
        simp only [he]
        split_ifs <;> first
          | omega
          | (refine congrArg p.1.2 (Fin.ext ?_)
             simp only [Fin.val_castSucc, Fin.val_castLT, Fin.val_cast, Fin.val_subNat]
             omega)
    · simp [-Fin.cycleIcc_def_le, Equiv.Perm.inv_def, Fin.append, Fin.addCases,
        Homeomorph.prodAssoc, Equiv.swap_apply_def, Fin.ext_iff]
      have hc := val_cycleIcc_of_lt_top (⟨n₂, by omega⟩ : Fin (m₂₃ + 1)) (Fin.last m₂₃)
        (⟨n₂ + b, by omega⟩ : Fin m₂₃).castSucc (Fin.castSucc_lt_last _)
      rw [Fin.val_castSucc] at hc
      dsimp only at hc
      rw [if_neg (by omega)] at hc
      have he : (Fin.subNat n₁ (Fin.cast (by omega) (Fin.natAdd m₁₂ b) : Fin (m₂₃ + n₁))
          (by simp; omega)) = (⟨n₂ + b, by omega⟩ : Fin m₂₃) := Fin.ext (by simp; omega)
      simp only [he]
      split_ifs <;> first
        | omega
        | (refine congrArg p.2 (Fin.ext ?_)
           simp only [Fin.val_castSucc, Fin.val_subNat, Fin.val_cast]
           omega)

/-- Coloured surfaces are gluing data in which relabelling carries the colours along and gluing
keeps those of the free points, first surface first. -/
theorem exists_colouring :
    ∃ (G : ModularGluingData.{0}) (e : ∀ g n, G.space g n ≃ (Fin n → Bool)),
      (∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (x : G.space g n) (i : Fin n),
        e g n (G.relabel σ x) i = e g n x (σ.symm i)) ∧
      (∀ (g₁ n₁ g₂ n₂ : ℕ) (x : G.space g₁ (n₁ + 1)) (y : G.space g₂ (n₂ + 1)),
        (∀ a : Fin n₁, e (g₁ + g₂) (n₁ + n₂) (G.glueSep rfl rfl (x, y)) (Fin.castAdd n₂ a) =
          e g₁ (n₁ + 1) x a.castSucc) ∧
        ∀ b : Fin n₂, e (g₁ + g₂) (n₁ + n₂) (G.glueSep rfl rfl (x, y)) (Fin.natAdd n₁ b) =
          e g₂ (n₂ + 1) y b.castSucc) ∧
      ∀ (g n : ℕ) (x : G.space g (n + 2)) (i : Fin n),
        e (g + 1) n (G.glueNonsep rfl x) i = e g (n + 2) x i.castSucc.castSucc :=
  ⟨colourData Bool, fun _ _ => Equiv.refl _, fun _ _ _ _ _ => rfl,
    fun _ n₁ _ n₂ x y =>
      ⟨fun a => Fin.append_left (fun a : Fin n₁ => (x : Fin (n₁ + 1) → Bool) a.castSucc)
          (fun b : Fin n₂ => (y : Fin (n₂ + 1) → Bool) b.castSucc) a,
        fun b => Fin.append_right (fun a : Fin n₁ => (x : Fin (n₁ + 1) → Bool) a.castSucc)
          (fun b : Fin n₂ => (y : Fin (n₂ + 1) → Bool) b.castSucc) b⟩,
    fun _ _ _ _ => rfl⟩

/-- Non-example: on coloured surfaces no gluing paints both free points with the colour of the
first point of the first surface, for such a gluing does not follow relabelling. -/
theorem not_exists_firstColour :
    ¬ ∃ (G : ModularGluingData.{0}) (e : ∀ g n, G.space g n ≃ (Fin n → Bool)),
      (∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (x : G.space g n) (i : Fin n),
        e g n (G.relabel σ x) i = e g n x (σ.symm i)) ∧
      ∀ (x : G.space 0 3) (y : G.space 0 1) (i : Fin 2),
        e 0 2 (G.glueSep (g₁ := 0) (n₁ := 2) (g₂ := 0) (n₂ := 0) rfl rfl (x, y)) i =
          e 0 3 x 0 := by
  rintro ⟨G, e, hr, hg⟩
  let x : G.space 0 3 := (e 0 3).symm ![true, false, false]
  let y : G.space 0 1 := (e 0 1).symm ![true]
  have h := G.relabel_glueSep (g := 0) (n := 2) (g₁ := 0) (n₁ := 2) (g₂ := 0) (n₂ := 0) rfl rfl
    (Equiv.swap 0 1) 1
  have h' := congrArg (fun f => e 0 2 (f (x, y)) 0) h
  simp only [ConcreteCategory.comp_apply, hr] at h'
  rw [hg] at h'
  erw [hg, hr] at h'
  have hx : e 0 3 x = ![true, false, false] := (e 0 3).apply_symm_apply _
  have hs : (finSumFinEquiv.permCongr
      ((Equiv.swap (0 : Fin 2) 1).sumCongr (1 : Equiv.Perm (Fin 1)))).symm 0 = 1 :=
    blockPerm_symm_castAdd (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin 1)) 0
  rw [hx, hs] at h'
  exact absurd h' (by decide)

/-- **Relabelling is an action.** If the surfaces are the elements of `T` and the maps `ρ n σ` fix
`t`, then these maps relabel the points of some gluing data exactly when they form left actions. -/
theorem exists_relabel_iff {T : Type} (ρ : ∀ n : ℕ, Equiv.Perm (Fin n) → T → T) (t : T)
    (ht : ∀ n σ, ρ n σ t = t) :
    (∃ (G : ModularGluingData.{0}) (e : ∀ g n, G.space g n ≃ T),
      ∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (x : G.space g n),
        e g n (G.relabel σ x) = ρ n σ (e g n x)) ↔
      (∀ n x, ρ n 1 x = x) ∧ ∀ n σ τ x, ρ n (σ * τ) x = ρ n σ (ρ n τ x) := by
  constructor
  · rintro ⟨G, e, h⟩
    refine ⟨fun n x => ?_, fun n σ τ x => ?_⟩
    · have h1 := h 0 n 1 ((e 0 n).symm x)
      rw [G.relabel_one] at h1
      simpa using h1.symm
    · have h1 := h 0 n (σ * τ) ((e 0 n).symm x)
      rw [G.relabel_mul, ConcreteCategory.comp_apply, h, h] at h1
      simpa using h1.symm
  · rintro ⟨h1, h2⟩
    let _ : TopologicalSpace T := ⊤
    exact ⟨{ space := fun _ _ => TopCat.of T
             relabel := fun σ => TopCat.ofHom ⟨ρ _ σ, continuous_top⟩
             glueSep := fun _ _ => TopCat.ofHom ⟨fun _ => t, continuous_top⟩
             glueNonsep := fun _ => TopCat.ofHom ⟨fun _ => t, continuous_top⟩
             relabel_one := fun _ n => ConcreteCategory.hom_ext _ _ (h1 n)
             relabel_mul := fun _ n σ τ => ConcreteCategory.hom_ext _ _ (h2 n σ τ)
             relabel_glueSep := fun _ _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => (ht _ _).symm
             relabel_glueNonsep := fun _ _ => ConcreteCategory.hom_ext _ _ fun _ => (ht _ _).symm
             glueNonsep_swap := fun _ => rfl
             glueSep_comm := fun _ _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => (ht _ _).symm
             glueNonsep_glueNonsep := fun _ _ => rfl
             glueSep_glueNonsep := fun _ _ _ _ _ _ => rfl
             glueSep_glueNonsep_cross := fun _ _ _ => rfl
             glueSep_assoc := fun _ _ _ _ _ _ _ _ => rfl },
      fun _ _ => Equiv.refl _, fun _ _ _ _ => rfl⟩

/-- Surfaces with colours, once glued or not, and one more that is glued twice. -/
def paintedData {A : Type} (p : ∀ n : ℕ, Fin n → A) (q : ∀ n₁ n₂ : ℕ, Fin n₁ ⊕ Fin n₂ → A)
    (hp : ∀ n i j, p n i = p n j) (hq₁ : ∀ n₁ n₂ i j, q n₁ n₂ (.inl i) = q n₁ n₂ (.inl j))
    (hc : ∀ n₁ n₂ i, q n₁ n₂ (.inl i) = q n₂ n₁ (.inr i)) : ModularGluingData.{0} :=
  letI (n : ℕ) : TopologicalSpace (Option (Bool × (Fin n → A))) := ⊤
  { space := fun _ n => TopCat.of (Option (Bool × (Fin n → A)))
    relabel := fun σ => TopCat.ofHom
      ⟨fun x => x.map fun s => (s.1, fun i => s.2 (σ.symm i)), continuous_top⟩
    glueSep := fun {g n g₁ n₁ g₂ n₂} _ h' => TopCat.ofHom
      ⟨fun z => match z.1, z.2 with
        | some (true, _), some (true, _) =>
          some (false, fun i => q n₁ n₂ (finSumFinEquiv.symm (Fin.cast h'.symm i)))
        | _, _ => none, continuous_top⟩
    glueNonsep := fun {g n g'} _ => TopCat.ofHom
      ⟨fun x => match x with
        | some (true, _) => some (false, p n)
        | _ => none, continuous_top⟩
    relabel_one := fun _ _ => ConcreteCategory.hom_ext _ _ fun x => by
      rcases x with _ | ⟨b, c⟩ <;> rfl
    relabel_mul := fun _ _ _ _ => ConcreteCategory.hom_ext _ _ fun x => by
      rcases x with _ | ⟨b, c⟩ <;> rfl
    relabel_glueSep := fun {g n g₁ n₁ g₂ n₂} h h' σ₁ σ₂ => ConcreteCategory.hom_ext _ _ fun x => by
      rcases x with ⟨_ | ⟨_ | _, c⟩, _ | ⟨_ | _, d⟩⟩ <;> try rfl
      subst h'
      refine congrArg (fun c => some (false, c)) (funext fun i => ?_)
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
      rcases s with a | b
      · refine Eq.trans ?_ (congrArg (fun k => q n₁ n₂ (finSumFinEquiv.symm k))
          (blockPerm_symm_castAdd σ₁ σ₂ a).symm)
        simpa using hq₁ n₁ n₂ a (σ₁.symm a)
      · refine Eq.trans ?_ (congrArg (fun k => q n₁ n₂ (finSumFinEquiv.symm k))
          (blockPerm_symm_natAdd σ₁ σ₂ b).symm)
        simpa [hc] using hq₁ n₂ n₁ b (σ₂.symm b)
    relabel_glueNonsep := fun _ _ => ConcreteCategory.hom_ext _ _ fun x => by
      rcases x with _ | ⟨_ | _, c⟩ <;> try rfl
      exact congrArg (fun c => some (false, c)) (funext fun i => hp _ _ _)
    glueNonsep_swap := fun _ => ConcreteCategory.hom_ext _ _ fun x => by
      rcases x with _ | ⟨_ | _, c⟩ <;> rfl
    glueSep_comm := fun {g n g₁ n₁ g₂ n₂} _ h' _ hc' => ConcreteCategory.hom_ext _ _ fun x => by
      rcases x with ⟨_ | ⟨_ | _, c⟩, _ | ⟨_ | _, d⟩⟩ <;> try rfl
      subst h'
      refine congrArg (fun c => some (false, c)) (funext fun i => ?_)
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
      rcases s with a | b <;> simp [hc]
    glueNonsep_glueNonsep := fun _ _ => ConcreteCategory.hom_ext _ _ fun x => by
      rcases x with _ | ⟨_ | _, c⟩ <;> rfl
    glueSep_glueNonsep := fun _ _ _ _ _ _ => ConcreteCategory.hom_ext _ _ fun x => by
      rcases x with ⟨_ | ⟨_ | _, c⟩, _ | ⟨_ | _, d⟩⟩ <;> rfl
    glueSep_glueNonsep_cross := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun x => by
      rcases x with ⟨_ | ⟨_ | _, c⟩, _ | ⟨_ | _, d⟩⟩ <;> rfl
    glueSep_assoc := fun _ _ _ _ _ _ _ _ => ConcreteCategory.hom_ext _ _ fun x => by
      rcases x with ⟨⟨_ | ⟨_ | _, c⟩, _ | ⟨_ | _, d⟩⟩, _ | ⟨_ | _, d⟩⟩ <;> rfl }

/-- **Gluing does not see the labels.** On coloured surfaces let gluing paint the free points, by
`p` when a surface is glued to itself and by `q` when two surfaces are glued, and let a second
gluing lead to one exceptional surface. These are gluing data exactly when the colours depend on
no label, and those of `q` not on the order of the two surfaces. -/
theorem exists_painting_iff {A : Type} [Nonempty A] (p : ∀ n : ℕ, Fin n → A)
    (q : ∀ n₁ n₂ : ℕ, Fin n₁ ⊕ Fin n₂ → A) :
    (∃ (G : ModularGluingData.{0}) (e : ∀ g n, G.space g n ≃ Option (Bool × (Fin n → A))),
      (∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (x : G.space g n),
        e g n (G.relabel σ x) = (e g n x).map fun s => (s.1, fun i => s.2 (σ.symm i))) ∧
      (∀ (g n g₁ n₁ g₂ n₂ : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
        (x : G.space g₁ (n₁ + 1)) (y : G.space g₂ (n₂ + 1)),
        e g n (G.glueSep h h' (x, y)) =
          match e g₁ (n₁ + 1) x, e g₂ (n₂ + 1) y with
          | some (true, _), some (true, _) =>
            some (false, fun i => q n₁ n₂ (finSumFinEquiv.symm (Fin.cast h'.symm i)))
          | _, _ => none) ∧
      ∀ (g n : ℕ) (x : G.space g (n + 2)), e (g + 1) n (G.glueNonsep rfl x) =
        match e g (n + 2) x with
        | some (true, _) => some (false, p n)
        | _ => none) ↔
      (∀ n i j, p n i = p n j) ∧ (∀ n₁ n₂ i j, q n₁ n₂ (.inl i) = q n₁ n₂ (.inl j)) ∧
        ∀ n₁ n₂ i, q n₁ n₂ (.inl i) = q n₂ n₁ (.inr i) := by
  constructor
  · rintro ⟨G, e, hr, hs, hn⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    refine ⟨fun n i j => ?_, fun n₁ n₂ i j => ?_, fun n₁ n₂ i => ?_⟩
    · have h := congrArg (fun f => e 1 n (f ((e 0 (n + 2)).symm (some (true, fun _ => a)))))
        (G.relabel_glueNonsep (g := 1) (n := n) (g' := 0) rfl (Equiv.swap i j))
      simp only [ConcreteCategory.comp_apply] at h
      erw [hn 0 n, hr, hr, hn 0 n] at h
      simp at h
      simpa using congrFun h i
    · have h := congrArg (fun f => e 0 (n₁ + n₂) (f ((e 0 (n₁ + 1)).symm (some (true, fun _ => a)),
          (e 0 (n₂ + 1)).symm (some (true, fun _ => a)))))
        (G.relabel_glueSep (g := 0) (g₁ := 0) (n₁ := n₁) (g₂ := 0) (n₂ := n₂) rfl rfl
          (Equiv.swap i j) 1)
      simp only [ConcreteCategory.comp_apply] at h
      erw [hs, hr, hr, hr, hs] at h
      simp at h
      have h' := congrFun h (Fin.castAdd n₂ i)
      have hb := blockPerm_symm_castAdd (Equiv.swap i j) (1 : Equiv.Perm (Fin n₂)) i
      rw [Equiv.Perm.sumCongr_swap_one] at hb
      rw [hb] at h'
      simpa using h'
    · have h := congrArg (fun f => e 0 (n₁ + n₂) (f ((e 0 (n₁ + 1)).symm (some (true, fun _ => a)),
          (e 0 (n₂ + 1)).symm (some (true, fun _ => a)))))
        (G.glueSep_comm (g := 0) (g₁ := 0) (n₁ := n₁) (g₂ := 0) (n₂ := n₂) rfl rfl rfl
          (Nat.add_comm _ _))
      simp only [ConcreteCategory.comp_apply] at h
      erw [hs, hr, hs] at h
      simp at h
      simpa using congrFun h (Fin.castAdd n₂ i)
  · rintro ⟨hp, hq, hc⟩
    refine ⟨paintedData p q hp hq hc, fun _ _ => Equiv.refl _, fun _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ _ x y => ?_, fun _ _ _ => rfl⟩
    rcases x with _ | ⟨_ | _, c⟩ <;> rcases y with _ | ⟨_ | _, d⟩ <;> rfl

/-- Every map to coloured surfaces with values is continuous when colours and values carry the
indiscrete topology. -/
theorem continuous_valued {A C X : Type} [TopologicalSpace X] {n : ℕ} (f : X → (Fin n → A) × C) :
    @Continuous _ _ _
      (@instTopologicalSpaceProd _ _ (@Pi.topologicalSpace _ _ fun _ => ⊤) ⊤) f := by
  let _ : TopologicalSpace A := ⊤
  let _ : TopologicalSpace C := ⊤
  exact (continuous_pi fun _ => continuous_top).prodMk continuous_top

/-- The colour of a free point of the first surface after gluing. -/
theorem colourData_glueSep_left {T : Type} [TopologicalSpace T] {g n g₁ n₁ g₂ n₂ : ℕ}
    (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) (x : Fin (n₁ + 1) → T) (y : Fin (n₂ + 1) → T)
    (i : Fin n) (a : Fin n₁) (hi : i.val = a.val) :
    ((colourData T).glueSep h h' (x, y) : Fin n → T) i = x a.castSucc := by
  subst h'
  obtain rfl : i = Fin.castAdd n₂ a := Fin.ext hi
  exact Fin.append_left (fun a : Fin n₁ => x a.castSucc) (fun b : Fin n₂ => y b.castSucc) a

/-- The colour of a free point of the second surface after gluing. -/
theorem colourData_glueSep_right {T : Type} [TopologicalSpace T] {g n g₁ n₁ g₂ n₂ : ℕ}
    (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) (x : Fin (n₁ + 1) → T) (y : Fin (n₂ + 1) → T)
    (i : Fin n) (b : Fin n₂) (hi : i.val = n₁ + b.val) :
    ((colourData T).glueSep h h' (x, y) : Fin n → T) i = y b.castSucc := by
  subst h'
  obtain rfl : i = Fin.natAdd n₁ b := Fin.ext hi
  exact Fin.append_right (fun a : Fin n₁ => x a.castSucc) (fun b : Fin n₂ => y b.castSucc) b

/-- Surfaces with a colour in `A` at every labelled point and a value in `C`. -/
def valuedData {A C : Type} (φ : A → A → C → C → C) (ψ : A → A → C → C)
    (h₁ : ∀ a b m k, φ a b m k = φ b a k m)
    (h₂ : ∀ a b m, ψ a b m = ψ b a m)
    (h₃ : ∀ a b c d m, ψ a b (ψ c d m) = ψ c d (ψ a b m))
    (h₄ : ∀ a b c d m k, ψ c d (φ a b m k) = φ a b m (ψ c d k))
    (h₅ : ∀ a b c d m k, ψ c d (φ a b m k) = ψ a b (φ c d m k))
    (h₆ : ∀ a b c d m k l, φ c d (φ a b m k) l = φ a b m (φ c d k l)) :
    ModularGluingData.{0} :=
  letI : TopologicalSpace A := ⊤
  letI : TopologicalSpace C := ⊤
  { space := fun _ n => TopCat.of ((Fin n → A) × C)
    relabel := fun σ => TopCat.ofHom ⟨fun x => (fun i => x.1 (σ.symm i), x.2), continuous_valued _⟩
    glueSep := fun {g n g₁ n₁ g₂ n₂} h h' => TopCat.ofHom
      ⟨fun p => ((colourData A).glueSep h h' (p.1.1, p.2.1),
        φ (p.1.1 (Fin.last n₁)) (p.2.1 (Fin.last n₂)) p.1.2 p.2.2), continuous_valued _⟩
    glueNonsep := fun {g n g'} h => TopCat.ofHom
      ⟨fun x => ((colourData A).glueNonsep h x.1,
        ψ (x.1 (Fin.last n).castSucc) (x.1 (Fin.last (n + 1))) x.2), continuous_valued _⟩
    relabel_one := fun _ _ => rfl
    relabel_mul := fun _ _ _ _ => rfl
    relabel_glueSep := fun {g n g₁ n₁ g₂ n₂} h h' σ₁ σ₂ => by
      refine ConcreteCategory.hom_ext _ _ fun p => Prod.ext ?_ ?_
      · exact congrArg (fun f => f (p.1.1, p.2.1)) ((colourData A).relabel_glueSep h h' σ₁ σ₂)
      · exact congrArg₂ (φ · · p.1.2 p.2.2)
          (congrArg p.1.1 (blockPerm_symm_natAdd σ₁ (1 : Equiv.Perm (Fin 1)) 0))
          (congrArg p.2.1 (blockPerm_symm_natAdd σ₂ (1 : Equiv.Perm (Fin 1)) 0))
    relabel_glueNonsep := fun h σ => by
      refine ConcreteCategory.hom_ext _ _ fun p => Prod.ext ?_ ?_
      · exact congrArg (fun f => f p.1) ((colourData A).relabel_glueNonsep h σ)
      · exact congrArg₂ (ψ · · p.2)
          (congrArg p.1 (blockPerm_symm_natAdd σ (1 : Equiv.Perm (Fin 2)) 0))
          (congrArg p.1 (blockPerm_symm_natAdd σ (1 : Equiv.Perm (Fin 2)) 1))
    glueNonsep_swap := fun h => by
      refine ConcreteCategory.hom_ext _ _ fun p => Prod.ext ?_ ?_
      · exact congrArg (fun f => f p.1) ((colourData A).glueNonsep_swap h)
      · exact (congrArg₂ (ψ · · p.2) (congrArg p.1 (Equiv.swap_apply_left _ _))
          (congrArg p.1 (Equiv.swap_apply_right _ _))).trans (h₂ _ _ _)
    glueSep_comm := fun {g n g₁ n₁ g₂ n₂} h h' hc hc' => by
      refine ConcreteCategory.hom_ext _ _ fun p => Prod.ext ?_ ?_
      · exact congrArg (fun f => f (p.1.1, p.2.1)) ((colourData A).glueSep_comm h h' hc hc')
      · exact h₁ _ _ _ _
    glueNonsep_glueNonsep := fun {g n g' g''} k₁ k₂ => by
      refine ConcreteCategory.hom_ext _ _ fun p => Prod.ext ?_ ?_
      · exact congrArg (fun f => f p.1) ((colourData A).glueNonsep_glueNonsep k₁ k₂)
      · refine Eq.trans ?_ (h₃ (p.1 (Fin.last (n + 2)).castSucc) (p.1 (Fin.last (n + 3)))
          (p.1 (Fin.last n).castSucc.castSucc.castSucc)
          (p.1 (Fin.last (n + 1)).castSucc.castSucc) p.2)
        refine congr (congrArg₂ ψ (congrArg p.1 ?_) (congrArg p.1 ?_))
          (congrArg₂ (ψ · · p.2) (congrArg p.1 ?_) (congrArg p.1 ?_)) <;>
        · rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
            Equiv.swap_apply_def]
          simp [Fin.ext_iff]
    glueSep_glueNonsep := fun {g n g₁ n₁ g₂ n₂ g₁₂ g₂'} h h' hg hg₂ hg' hn => by
      refine ConcreteCategory.hom_ext _ _ fun p => Prod.ext ?_ ?_
      · exact congrArg (fun f => f (p.1.1, p.2.1))
          ((colourData A).glueSep_glueNonsep h h' hg hg₂ hg' hn)
      · refine Eq.trans ?_ ((h₄ (p.1.1 (Fin.last n₁)) (p.2.1 (Fin.last (n₂ + 2)))
          (p.2.1 (Fin.last n₂).castSucc.castSucc) (p.2.1 (Fin.last (n₂ + 1)).castSucc)
            p.1.2 p.2.2).trans ?_)
        · exact congrArg₂ (ψ · · _)
            (colourData_glueSep_right h h' _ _ _ (Fin.last n₂).castSucc (by simp; omega))
            (colourData_glueSep_right h h' _ _ _ (Fin.last (n₂ + 1)) (by simp; omega))
        · refine congr (congrArg₂ (φ (p.1.1 (Fin.last n₁))) (congrArg p.2.1 ?_) rfl)
            (congrArg₂ (ψ · · p.2.2) (congrArg p.2.1 ?_) (congrArg p.2.1 ?_)) <;>
          · rw [Equiv.eq_symm_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
              Equiv.swap_apply_def]
            simp [Fin.ext_iff]
    glueSep_glueNonsep_cross := fun {g g₁₂ g₁ g₂ n₁ n₂} h h' hg => by
      refine ConcreteCategory.hom_ext _ _ fun p => Prod.ext ?_ ?_
      · exact congrArg (fun f => f (p.1.1, p.2.1)) ((colourData A).glueSep_glueNonsep_cross h h' hg)
      · have key : ∀ (x : Fin (n₁ + 2) → A) (y : Fin (n₂ + 2) → A) (m : C),
            ψ (((colourData A).glueSep h h' (x, y) : Fin (n₁ + n₂ + 2) → A)
                (Fin.cycleIcc ⟨n₁, by omega⟩ ⟨n₁ + n₂, by omega⟩ (Fin.last (n₁ + n₂)).castSucc))
              (((colourData A).glueSep h h' (x, y) : Fin (n₁ + n₂ + 2) → A)
                (Fin.cycleIcc ⟨n₁, by omega⟩ ⟨n₁ + n₂, by omega⟩ (Fin.last (n₁ + n₂ + 1)))) m =
              ψ (x (Fin.last n₁).castSucc) (y (Fin.last n₂).castSucc) m := fun x y m =>
          congrArg₂ (ψ · · m)
            (colourData_glueSep_left h h' x y _ (Fin.last n₁) (by
              rw [show (Fin.last (n₁ + n₂)).castSucc = (⟨n₁ + n₂, by omega⟩ : Fin (n₁ + n₂ + 2))
                from Fin.ext rfl, Fin.cycleIcc_of_last (Fin.le_def.2 (by simp))]
              rfl))
            (colourData_glueSep_right h h' x y _ (Fin.last n₂) (by
              rw [Fin.cycleIcc_of_gt (Fin.lt_def.2 (by simp))]
              simp; omega))
        refine (key _ _ _).trans ((h₅ _ _ _ _ _ _).trans (Eq.trans ?_ (key _ _ _).symm))
        refine congr (congrArg₂ ψ (congrArg p.1.1 ?_) (congrArg p.2.1 ?_))
          (congrArg₂ (φ · · p.1.2 p.2.2) (congrArg p.1.1 ?_) (congrArg p.2.1 ?_)) <;> simp
    glueSep_assoc := fun {g n g₁ n₁ g₂ n₂ g₃ n₃ g₁₂ m₁₂ g₂₃ m₂₃} hA hA' hB hB' hC hC' hD hD' => by
      refine ConcreteCategory.hom_ext _ _ fun p => Prod.ext ?_ ?_
      · exact congrArg (fun f => f ((p.1.1.1, p.1.2.1), p.2.1))
          ((colourData A).glueSep_assoc hA hA' hB hB' hC hC' hD hD')
      · refine Eq.trans ?_ ((h₆ (p.1.1.1 (Fin.last n₁)) (p.1.2.1 (Fin.last (n₂ + 1)))
          (p.1.2.1 (Fin.last n₂).castSucc) (p.2.1 (Fin.last n₃)) p.1.1.2 p.1.2.2 p.2.2).trans
            (Eq.symm ?_))
        · exact congrArg (φ · _ _ _)
            (colourData_glueSep_right hA hA' _ _ _ (Fin.last n₂) (by simp; omega))
        · refine congrArg₂ (fun a k => φ _ a _ k)
            ((colourData_glueSep_left hC hC' _ _ _ (Fin.last n₂) ?_).trans
              (congrArg p.1.2.1 ?_)) (congrArg (φ · _ _ _) (congrArg p.1.2.1 ?_))
          · exact congrArg Fin.val (Fin.cycleIcc_of_last (i := ⟨n₂, by omega⟩) (Fin.le_last _))
          · simp
          · simp }

/-- **Coloured surfaces with values.** Let every surface carry a colour at each labelled point and a
value; let gluing forget the colours `a`, `b` of the glued points and combine the values by
`φ a b`, or change the one value by `ψ a b`. These are gluing data exactly when the two
operations are symmetric, commute, and are associative, as the operations of a commutative
Frobenius algebra are. -/
theorem exists_valued_iff {A C : Type} (φ : A → A → C → C → C) (ψ : A → A → C → C) :
    (∃ (G : ModularGluingData.{0}) (e : ∀ g n, G.space g n ≃ (Fin n → A) × C),
      (∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (x : G.space g n),
        e g n (G.relabel σ x) = (fun i => (e g n x).1 (σ.symm i), (e g n x).2)) ∧
      (∀ (g₁ n₁ g₂ n₂ : ℕ) (x : G.space g₁ (n₁ + 1)) (y : G.space g₂ (n₂ + 1)),
        e (g₁ + g₂) (n₁ + n₂) (G.glueSep rfl rfl (x, y)) =
          (Fin.append (fun a => (e g₁ (n₁ + 1) x).1 a.castSucc)
              (fun b => (e g₂ (n₂ + 1) y).1 b.castSucc),
            φ ((e g₁ (n₁ + 1) x).1 (Fin.last n₁)) ((e g₂ (n₂ + 1) y).1 (Fin.last n₂))
              (e g₁ (n₁ + 1) x).2 (e g₂ (n₂ + 1) y).2)) ∧
      ∀ (g n : ℕ) (x : G.space g (n + 2)),
        e (g + 1) n (G.glueNonsep rfl x) = (fun i => (e g (n + 2) x).1 i.castSucc.castSucc,
          ψ ((e g (n + 2) x).1 (Fin.last n).castSucc) ((e g (n + 2) x).1 (Fin.last (n + 1)))
            (e g (n + 2) x).2)) ↔
      (∀ a b m k, φ a b m k = φ b a k m) ∧ (∀ a b m, ψ a b m = ψ b a m) ∧
      (∀ a b c d m, ψ a b (ψ c d m) = ψ c d (ψ a b m)) ∧
      (∀ a b c d m k, ψ c d (φ a b m k) = φ a b m (ψ c d k)) ∧
      (∀ a b c d m k, ψ c d (φ a b m k) = ψ a b (φ c d m k)) ∧
      ∀ a b c d m k l, φ c d (φ a b m k) l = φ a b m (φ c d k l) := by
  constructor
  · rintro ⟨G, e, hr, hs, hn⟩
    refine ⟨fun a b m k => ?_, fun a b m => ?_, fun a b c d m => ?_, fun a b c d m k => ?_,
      fun a b c d m k => ?_, fun a b c d m k l => ?_⟩
    · have h := congrArg (fun f => (e 0 0 (f ((e 0 1).symm (![a], m), (e 0 1).symm (![b], k)))).2)
        (G.glueSep_comm (g := 0) (n := 0) (g₁ := 0) (n₁ := 0) (g₂ := 0) (n₂ := 0) rfl rfl rfl rfl)
      simp only [ConcreteCategory.comp_apply] at h
      erw [hs 0 0 0 0, hr, hs 0 0 0 0] at h
      simpa using h
    · have h := congrArg (fun f => (e 1 0 (f ((e 0 2).symm (![b, a], m)))).2)
        (G.glueNonsep_swap (g := 1) (n := 0) (g' := 0) rfl)
      simp only [ConcreteCategory.comp_apply] at h
      erw [hn 0 0, hn 0 0, hr] at h
      simpa using h
    · have h := congrArg (fun f => (e 2 0 (f ((e 0 4).symm (![c, d, a, b], m)))).2)
        (G.glueNonsep_glueNonsep (g := 2) (n := 0) (g' := 1) (g'' := 0) rfl rfl)
      simp only [ConcreteCategory.comp_apply] at h
      erw [hn 1 0, hn 1 0, hn 0 2, hn 0 2, hr] at h
      simp at h
      exact h
    · have h := congrArg (fun f => (e 1 0 (f ((e 0 1).symm (![a], m),
          (e 0 3).symm (![c, d, b], k)))).2)
        (G.glueSep_glueNonsep (g := 1) (n := 0) (g₁ := 0) (n₁ := 0) (g₂ := 0) (n₂ := 0) (g₁₂ := 0)
          (g₂' := 1) rfl rfl rfl rfl rfl rfl)
      simp only [ConcreteCategory.comp_apply] at h
      erw [hn 0 0, hs 0 0 0 2, hs 0 0 1 0, hn 0 1, hr] at h
      simp at h
      exact h
    · have h := congrArg (fun f => (e 1 0 (f ((e 0 2).symm (![c, a], m),
          (e 0 2).symm (![d, b], k)))).2)
        (G.glueSep_glueNonsep_cross (g := 1) (g₁₂ := 0) (g₁ := 0) (g₂ := 0) (n₁ := 0) (n₂ := 0)
          rfl rfl rfl)
      simp only [ConcreteCategory.comp_apply] at h
      erw [hn 0 0, hr, hs 0 1 0 1, hn 0 0, hr, hs 0 1 0 1, hr, hr] at h
      simp at h
      exact h
    · have h := congrArg (fun f => (e 0 0 (f (((e 0 1).symm (![a], m),
          (e 0 2).symm (![c, b], k)), (e 0 1).symm (![d], l)))).2)
        (G.glueSep_assoc (g := 0) (n := 0) (g₁ := 0) (n₁ := 0) (g₂ := 0) (n₂ := 0) (g₃ := 0)
          (n₃ := 0) (g₁₂ := 0) (m₁₂ := 0) (g₂₃ := 0) (m₂₃ := 0) rfl rfl rfl rfl rfl rfl rfl rfl)
      simp only [ConcreteCategory.comp_apply] at h
      erw [hs 0 0 0 0, hs 0 0 0 1, hs 0 0 0 0, hr, hs 0 1 0 0, hr] at h
      simp at h
      exact h
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨valuedData φ ψ h₁ h₂ h₃ h₄ h₅ h₆, fun _ _ => Equiv.refl _, fun _ _ _ _ => rfl,
      fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The genus weight `2^{1-g} = θ(e^g)` of the Frobenius algebra `(ℚ, θ = 2 · id)`. -/
def lineCoeff (g : ℕ) : ℚ := 2 ^ (1 - (g : ℤ))

/-- `2^{1-(a+b)} = 2^{1-a} 2^{1-b} / 2`. -/
theorem lineCoeff_add (a b : ℕ) : lineCoeff (a + b) = lineCoeff a * lineCoeff b * (1 / 2) := by
  simp only [lineCoeff]
  rw [one_div, ← zpow_neg_one, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
  congr 1; push_cast; ring

/-- `2^{1-(a+1)} = 2^{1-a} / 2`. -/
theorem lineCoeff_succ (a : ℕ) : lineCoeff (a + 1) = lineCoeff a * (1 / 2) := by
  simp only [lineCoeff]
  rw [one_div, ← zpow_neg_one, ← zpow_add₀ two_ne_zero]
  congr 1; push_cast; ring

/-- The correlators `2^{1-g} v₁⋯vₙ` in degree `0`, zero in positive degree. -/
def lineCochain (g n k : ℕ) :
    (pointData.space g n).SimplexCochain (MultilinearMap ℚ (fun _ : Fin n => ℚ) ℚ) k :=
  fun _ => if k = 0 then lineCoeff g • MultilinearMap.mkPiAlgebra ℚ (Fin n) ℚ else 0

/-- The 2d TQFT of `(ℚ, θ = 2 · id)` as a cohomological field theory over a point. -/
def lineTQFT : CohomologicalFieldTheory pointData ℚ ℚ where
  pairing := 2 • LinearMap.mul ℚ ℚ
  pairing_comm v w := by simp only [LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
    Module.End.mul_apply, LinearMap.mul_apply_apply, Module.End.ofNat_apply, mul_comm]
  rank := 1
  copairing _ := (1, 1 / 2)
  copairing_spec v := by simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Module.End.mul_apply,
    LinearMap.mul_apply_apply, mul_one, Module.End.ofNat_apply, one_div, smul_eq_mul,
    Finset.sum_const, Finset.card_singleton, one_smul]; ring
  cochain := lineCochain
  cochain_mem g n k := by
    refine AddMonoidHom.mem_ker.2 (funext fun σ => ?_)
    rcases k with _ | k
    · simp only [Nat.reduceAdd, singularCoboundary, Int.reduceNeg, Fin.sum_univ_two, Fin.isValue,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_smul, Nat.mod_succ, pow_one, neg_smul,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, lineCochain, ↓reduceIte, add_neg_cancel, Pi.zero_apply]
    · simp only [singularCoboundary, Int.reduceNeg, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      lineCochain, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, smul_zero,
      Finset.sum_const_zero, Pi.zero_apply]
  relabel_sub_mem g n k σ := by
    refine mem_of_eq_zero (funext fun s => ?_)
    rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    ext
    rcases k with _ | k
    · simp only [pullCochain, lineCochain, ↓reduceIte, smul_apply, MultilinearMap.mkPiAlgebra_apply,
      Finset.prod_const_one, smul_eq_mul, mul_one, MultilinearMap.domDomCongr_apply]
    · simp only [pullCochain, lineCochain, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      zero_apply, MultilinearMap.domDomCongr_apply]
  glueSep_sub_mem := by
    intro g n g₁ n₁ g₂ n₂ h h' k
    subst h h'
    refine mem_of_eq_zero (funext fun σ => ?_)
    rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    rcases k with _ | k
    · ext
      simp only [pullCochain, lineCochain, ↓reduceIte, smul_apply, MultilinearMap.mkPiAlgebra_apply,
        Finset.prod_const_one, smul_eq_mul, mul_one, crossCochain, Nat.reduceAdd,
        Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, finCongr_refl, Equiv.trans_refl,
        MultilinearMap.domCoprod, Fin.val_eq_zero, one_div, tsub_self,
        LinearMap.compMultilinearMap_domDomCongr, Finset.sum_const, Finset.card_singleton, one_smul,
        LinearMap.compMultilinearMap_apply, MultilinearMap.domDomCongr_apply,
        MultilinearMap.domCoprodDep_apply, MultilinearMap.evalLast_apply, Fin.prod_univ_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last, one_mul, LinearMap.mul'_apply]
      rw [lineCoeff_add]; ring
    · simp only [TopCat.pullCochain, TopCat.crossCochain]
      rw [Finset.sum_eq_zero]
      · simp only [lineCochain, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      · intro p _
        ext
        by_cases hp : (p : ℕ) = 0
        · have h2 : k + 1 - (p : ℕ) ≠ 0 := by omega
          simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, finCongr_refl,
            Equiv.trans_refl, lineCochain, Fin.val_eq_zero_iff, one_div, h2, ↓reduceIte,
            LinearMap.compMultilinearMap_domDomCongr, Finset.sum_const, Finset.card_singleton,
            one_smul, LinearMap.compMultilinearMap_apply, MultilinearMap.domDomCongr_apply,
            MultilinearMap.domCoprod_apply, MultilinearMap.evalLast_apply, zero_apply, tmul_zero,
            map_zero]
        · simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, finCongr_refl,
          Equiv.trans_refl, lineCochain, hp, ↓reduceIte, one_div,
          LinearMap.compMultilinearMap_domDomCongr, Finset.sum_const, Finset.card_singleton,
          one_smul, LinearMap.compMultilinearMap_apply, MultilinearMap.domDomCongr_apply,
          MultilinearMap.domCoprod_apply, MultilinearMap.evalLast_apply, zero_apply, zero_tmul,
          map_zero]
  glueNonsep_sub_mem := by
    intro g n g' h k
    subst h
    refine mem_of_eq_zero (funext fun σ => ?_)
    rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    ext
    rcases k with _ | k
    · simp only [pullCochain, lineCochain, ↓reduceIte, smul_apply, MultilinearMap.mkPiAlgebra_apply,
      Finset.prod_const_one, smul_eq_mul, mul_one, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, one_div, Finset.sum_const, Finset.card_singleton, one_smul,
      MultilinearMap.evalLast_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      one_mul]
      rw [lineCoeff_succ]; ring
    · simp only [pullCochain, lineCochain, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      zero_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, one_div, Finset.sum_const,
      Finset.card_singleton, one_smul, MultilinearMap.evalLast_apply]

/-- The TQFT correlators `θ(e^g v₁⋯vₙ) = 2^{1-g} v₁⋯vₙ` of the Frobenius algebra
`(ℚ, θ = 2 · id)`, with `η(v, w) = 2vw`, form a cohomological field theory over a point. -/
theorem exists_frobenius_pointData :
    ∃ F : CohomologicalFieldTheory pointData ℚ ℚ, (∀ v w, F.pairing v w = 2 * (v * w)) ∧
      ∀ g n (s : (toSSet.obj (pointData.space g n)) _⦋0⦌) (v : Fin n → ℚ),
        F.cochain g n 0 s v = 2 ^ (1 - (g : ℤ)) * ∏ i, v i :=
  ⟨lineTQFT, fun v w => by simp only [lineTQFT, one_div, LinearMap.smul_apply, nsmul_eq_mul,
    Nat.cast_ofNat, Module.End.mul_apply, LinearMap.mul_apply_apply, Module.End.ofNat_apply],
    fun g n s v => by
    simp only [lineTQFT, one_div, lineCochain, ↓reduceIte, lineCoeff, smul_apply,
      MultilinearMap.mkPiAlgebra_apply, smul_eq_mul]⟩

/-- Non-instance: with `η(v, w) = 2vw`, the genus-independent correlators `v₁⋯vₙ` are not a
cohomological field theory (the non-separating gluing must multiply by `η⁻¹(1, 1) = 1/2`). -/
theorem not_cohFT_unweighted (F : CohomologicalFieldTheory pointData ℚ ℚ)
    (hη : ∀ v w, F.pairing v w = 2 * (v * w)) :
    ¬ ∀ g n (s : (toSSet.obj (pointData.space g n)) _⦋0⦌) (v : Fin n → ℚ),
      F.cochain g n 0 s v = ∏ i, v i := by
  intro hΩ
  have hc := F.copairing_spec 1
  simp only [hη, one_mul, smul_eq_mul] at hc
  have h := F.glueNonsep_sub_mem (g := 1) (n := 1) (g' := 0) rfl 0
  rw [singularCoboundaries_zero, AddSubgroup.mem_bot, sub_eq_zero] at h
  let s : (toSSet.obj (pointData.space 0 (1 + 2))) _⦋0⦌ :=
    (TopCat.toSSetObjEquiv _ (op ⦋0⦌)).symm (ContinuousMap.const _ PUnit.unit)
  have h2 := DFunLike.congr_fun (congrFun h s) (fun _ => 1)
  have hL : pullCochain _ (pointData.glueNonsep (n := 1) (rfl : 0 + 1 = 1)) 0 (F.cochain 1 1 0) s
      (fun _ => 1) = 1 := by
    simp only [pullCochain, Nat.reduceAdd, hΩ, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.prod_const_one]
  have h3 : (1 : ℚ) = ∑ i, (F.copairing i).1 * (F.copairing i).2 := by
    refine hL.symm.trans (h2.trans ?_)
    simp only [sum_apply, MultilinearMap.evalLast_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΩ]
    show ∏ j : Fin 3, _ = _
    rw [Fin.prod_univ_three]
    show (1 : ℚ) * (F.copairing i).1 * (F.copairing i).2 = (F.copairing i).1 * (F.copairing i).2
    ring
  have e : ∑ i, (F.copairing i).1 * (F.copairing i).2 = 1 / 2 := by
    have : ∑ i, 2 * ((F.copairing i).1 * (F.copairing i).2) = 1 := by
      simpa only [mul_assoc] using hc
    rw [← Finset.mul_sum] at this; linarith
  rw [e] at h3; norm_num at h3

/-- Degenerate case: over every gluing data, the zero theory (`V = 0`, empty copairing, all
classes zero) is a cohomological field theory. -/
theorem exists_zero (G : ModularGluingData.{u}) (K : Type*) [CommRing K] :
    ∃ F : CohomologicalFieldTheory G K PUnit, F.rank = 0 ∧ ∀ g n k, F.cochain g n k = 0 :=
  ⟨{ pairing := 0
     pairing_comm := fun _ _ => rfl
     rank := 0
     copairing := Fin.elim0
     copairing_spec := fun _ => Subsingleton.elim _ _
     cochain := fun _ _ _ => 0
     cochain_mem := fun _ _ _ => zero_mem _
     relabel_sub_mem := fun _ _ _ _ => mem_of_eq_zero (funext fun s => by
       ext; simp only [TopCat.pullCochain, Pi.zero_apply, Pi.sub_apply, sub_apply,
         MultilinearMap.domDomCongr_apply, zero_apply, sub_zero])
     glueSep_sub_mem := fun _ _ _ => mem_of_eq_zero (funext fun s => by
       simp only [TopCat.pullCochain, TopCat.crossCochain, Finset.univ_eq_empty,
         LinearMap.compMultilinearMap_domDomCongr, Finset.sum_empty, Pi.sub_apply,
         Finset.sum_const_zero, sub_zero, Pi.zero_apply])
     glueNonsep_sub_mem := fun _ _ => mem_of_eq_zero (funext fun s => by
       simp only [TopCat.pullCochain, Finset.univ_eq_empty, Pi.zero_apply, Finset.sum_empty,
         Pi.sub_apply, sub_zero]) }, rfl, fun _ _ _ => rfl⟩

/-- `∑ᵢ η(v, yᵢ) xᵢ = v`: the copairing also inverts `η` from the other side. -/
theorem copairing_spec_swap {G : ModularGluingData.{u}} (F : CohomologicalFieldTheory G K V)
    (v : V) : ∑ i, F.pairing v (F.copairing i).2 • (F.copairing i).1 = v := by
  have hz : ∀ z : V, (∀ w, F.pairing w z = 0) → z = 0 := fun z hz => by
    rw [← F.copairing_spec z]
    exact Finset.sum_eq_zero fun i _ => by rw [F.pairing_comm, hz, zero_smul]
  rw [← sub_eq_zero]
  refine hz _ fun w => ?_
  rw [F.pairing_comm]
  have hw := congrArg (F.pairing v) (F.copairing_spec w)
  simp only [map_sum, map_smul, smul_eq_mul] at hw
  simp only [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, sub_eq_zero]
  rw [← hw]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [F.pairing_comm (F.copairing i).1 w]; ring

/-- Agreement with `LinearMap.IsNondegenerate` (catalogue `qt-def-nondegenerate-pairing`): the
copairing `1 ↦ ∑ᵢ xᵢ ⊗ yᵢ` makes both snakes of `η` the identity. -/
theorem snakes_copairing {G : ModularGluingData.{u}} (F : CohomologicalFieldTheory G K V) :
    LinearMap.leftSnake F.pairing
        (LinearMap.toSpanSingleton K _ (∑ i, (F.copairing i).1 ⊗ₜ[K] (F.copairing i).2)) =
      LinearMap.id ∧
    LinearMap.rightSnake F.pairing
        (LinearMap.toSpanSingleton K _ (∑ i, (F.copairing i).1 ⊗ₜ[K] (F.copairing i).2)) =
      LinearMap.id := by
  constructor
  · ext v
    simp only [LinearMap.leftSnake, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      TensorProduct.rid_symm_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
      LinearMap.toSpanSingleton_apply, one_smul, TensorProduct.tmul_sum, map_sum,
      TensorProduct.assoc_symm_tmul, TensorProduct.lift.tmul, TensorProduct.lid_tmul]
    exact F.copairing_spec v
  · ext w
    simp only [LinearMap.rightSnake, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      TensorProduct.lid_symm_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
      LinearMap.toSpanSingleton_apply, one_smul, TensorProduct.sum_tmul, map_sum,
      TensorProduct.assoc_tmul, TensorProduct.lift.tmul, TensorProduct.rid_tmul]
    exact (Finset.sum_congr rfl fun i _ => by rw [F.pairing_comm]).trans
      (copairing_spec_swap F w)

/-- Agreement: the pairing of a cohomological field theory is nondegenerate in the sense of
`LinearMap.IsNondegenerate`. -/
theorem isNondegenerate_pairing {G : ModularGluingData.{u}}
    (F : CohomologicalFieldTheory G K V) : F.pairing.IsNondegenerate :=
  ⟨⟨_, (snakes_copairing F).1⟩, ⟨_, (snakes_copairing F).2⟩⟩

/-- `i ↦ i + o` as a simplicial operator `⦋a⦌ ⟶ ⦋b⦌`. -/
def shiftHom (a b o : ℕ) (h : a + o ≤ b) : ⦋a⦌ ⟶ ⦋b⦌ :=
  SimplexCategory.mkHom ⟨fun i => ⟨i + o, by have := i.2; omega⟩,
    fun _ _ (hxy : _ ≤ _) => Nat.add_le_add_right hxy _⟩

/-- The values of `shiftHom`. -/
theorem shiftHom_apply (a b o : ℕ) (h : a + o ≤ b) (x : Fin (a + 1)) :
    ((shiftHom a b o h).toOrderHom x : ℕ) = x + o := rfl

/-- Simplicial operators with the same values are equal. -/
theorem hom_ext' {a b : ℕ} {f g : ⦋a⦌ ⟶ ⦋b⦌}
    (h : ∀ x : Fin (a + 1), (f.toOrderHom x : ℕ) = g.toOrderHom x) : f = g := by
  ext x : 3; exact Fin.ext (h x)

/-- The values of the coface `δ i`: it skips `i`. -/
theorem δ_apply {n : ℕ} (i : Fin (n + 2)) (x : Fin (n + 1)) :
    ((SimplexCategory.δ i).toOrderHom x : ℕ) = if (x : ℕ) < i then (x : ℕ) else (x : ℕ) + 1 := by
  show ((i.succAbove x : Fin (n + 2)) : ℕ) = _
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt i x (Fin.lt_def.2 h)]; rfl
  · rw [Fin.succAbove_of_le_castSucc i x (Fin.le_def.2 (Nat.le_of_not_lt h))]; rfl

/-- The values of the coface `δ i`, as a disjunction. -/
theorem δ_cases {n : ℕ} (i : Fin (n + 2)) (x : Fin (n + 1)) :
    ((x : ℕ) < i ∧ ((SimplexCategory.δ i).toOrderHom x : ℕ) = x) ∨
      ((i : ℕ) ≤ x ∧ ((SimplexCategory.δ i).toOrderHom x : ℕ) = x + 1) := by
  rw [δ_apply]; split_ifs with h <;> omega

/-- A cochain family evaluated along two simplicial operators with the same values. -/
theorem map_eq_of_val {X : TopCat.{u}} {F : Type*} [AddCommGroup F]
    (c : ∀ r, X.SimplexCochain F r) {r q b : ℕ} (hr : r = q) (f : ⦋r⦌ ⟶ ⦋b⦌) (g : ⦋q⦌ ⟶ ⦋b⦌)
    (hfg : ∀ x : Fin (r + 1), (f.toOrderHom x : ℕ) = x + (b - r))
    (hg : ∀ x : Fin (q + 1), (g.toOrderHom x : ℕ) = x + (b - q)) (y : (toSSet.obj X) _⦋b⦌) :
    c r ((toSSet.obj X).map f.op y) = c q ((toSSet.obj X).map g.op y) := by
  subst hr
  rw [hom_ext' fun x => (hfg x).trans (hg x).symm]

section Cross

variable {A B : TopCat.{u}} {W₁ W₂ W : Type*} [AddCommGroup W₁] [AddCommGroup W₂]
  [AddCommGroup W]

/-- For `α` concentrated in degree `p`, the degree-`(p + q)` cross product is the single term
`m (α_p (front p-face)) (β_q (back q-face))`. -/
theorem crossCochain_concentrated (m : W₁ →+ W₂ →+ W) {p q : ℕ}
    (α : ∀ p', A.SimplexCochain W₁ p') (β : ∀ q', B.SimplexCochain W₂ q')
    (hα : ∀ p', p' ≠ p → α p' = 0) (σ : (toSSet.obj (TopCat.of (A × B))) _⦋p + q⦌) :
    crossCochain (fun a b => m a b) α β (p + q) σ =
      m (α p ((toSSet.obj A).map (shiftHom p (p + q) 0 (by omega)).op
          ((toSSet.map (TopCat.ofHom ContinuousMap.fst)).app (op ⦋p + q⦌) σ)))
        (β q ((toSSet.obj B).map (shiftHom q (p + q) p (by omega)).op
          ((toSSet.map (TopCat.ofHom ContinuousMap.snd)).app (op ⦋p + q⦌) σ))) := by
  unfold crossCochain
  rw [Finset.sum_eq_single ⟨p, by omega⟩]
  · refine congrArg (m _) (map_eq_of_val β (Nat.add_sub_cancel_left p q) _ _
      (fun x => ?_) (fun x => by rw [shiftHom_apply]; omega) _)
    show (x : ℕ) + p = (x : ℕ) + (p + q - (p + q - p))
    omega
  · intro p' _ hp'
    rw [hα p' (fun h => hp' (Fin.ext h))]
    simp only [Pi.zero_apply, map_zero, AddMonoidHom.zero_apply]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Positive-degree test of the Alexander–Whitney cross product: for a `p`-cocycle `α`
(concentrated in degree `p`) and a family `β` whose degree-`q` part is a cocycle, the
degree-`(p + q)` part of `α × β` is a cocycle. -/
theorem crossCochain_mem_singularCocycles (m : W₁ →+ W₂ →+ W) (p q : ℕ)
    (α : ∀ p', A.SimplexCochain W₁ p') (β : ∀ q', B.SimplexCochain W₂ q')
    (hα : ∀ p', p' ≠ p → α p' = 0) (hαc : α p ∈ A.singularCocycles W₁ p)
    (hβc : β q ∈ B.singularCocycles W₂ q) :
    crossCochain (fun a b => m a b) α β (p + q) ∈
      (TopCat.of (A × B)).singularCocycles W (p + q) := by
  refine AddMonoidHom.mem_ker.2 (funext fun τ => ?_)
  set a := (toSSet.map (TopCat.ofHom ContinuousMap.fst)).app (op ⦋p + q + 1⦌) τ
  set b := (toSSet.map (TopCat.ofHom ContinuousMap.snd)).app (op ⦋p + q + 1⦌) τ
  have key : ∀ i : Fin (p + q + 2), crossCochain (fun a b => m a b) α β (p + q)
      ((toSSet.obj (TopCat.of (A × B))).δ i τ) =
      m (α p ((toSSet.obj A).map (shiftHom p (p + q) 0 (by omega) ≫ SimplexCategory.δ i).op a))
        (β q ((toSSet.obj B).map
          (shiftHom q (p + q) p (by omega) ≫ SimplexCategory.δ i).op b)) := by
    intro i
    rw [crossCochain_concentrated m α β hα]
    simp only [SimplicialObject.δ, NatTrans.naturality_apply, op_comp,
      Functor.map_comp_apply, a, b]
  have hA := congrFun (AddMonoidHom.mem_ker.1 hαc)
    ((toSSet.obj A).map (shiftHom (p + 1) (p + q + 1) 0 (by omega)).op a)
  have hB := congrFun (AddMonoidHom.mem_ker.1 hβc)
    ((toSSet.obj B).map (shiftHom (q + 1) (p + q + 1) p (by omega)).op b)
  simp only [singularCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply,
    SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp] at hA hB
  rw [Fin.sum_univ_castSucc] at hA
  rw [Fin.sum_univ_succ] at hB
  have I5 : SimplexCategory.δ (Fin.last (p + 1)) ≫ shiftHom (p + 1) (p + q + 1) 0 (by omega) =
      shiftHom p (p + q + 1) 0 (by omega) := hom_ext' fun x => by
    have h1 := δ_cases (Fin.last (p + 1)) x
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      shiftHom_apply, Fin.val_last] at h1 ⊢
    omega
  have I6 : SimplexCategory.δ 0 ≫ shiftHom (q + 1) (p + q + 1) p (by omega) =
      shiftHom q (p + q + 1) (p + 1) (by omega) := hom_ext' fun x => by
    have h1 := δ_cases (0 : Fin (q + 2)) x
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      shiftHom_apply, Fin.val_zero] at h1 ⊢
    omega
  rw [I5] at hA
  rw [I6] at hB
  show ∑ i : Fin (p + q + 2), ((-1 : ℤ) ^ (i : ℕ)) •
    crossCochain (fun a b => m a b) α β (p + q) ((toSSet.obj (TopCat.of (A × B))).δ i τ) = 0
  simp only [key]
  have hpq : p + 1 + (q + 1) = p + q + 2 := by omega
  rw [← (finCongr hpq).sum_comp, Fin.sum_univ_add]
  have e1 : ∀ j : Fin (p + 1),
      shiftHom p (p + q) 0 (by omega) ≫ SimplexCategory.δ
        (finCongr hpq (Fin.castAdd (q + 1) j)) =
      SimplexCategory.δ j.castSucc ≫ shiftHom (p + 1) (p + q + 1) 0 (by omega) :=
    fun j => hom_ext' fun x => by
      have h1 := δ_cases (finCongr hpq (Fin.castAdd (q + 1) j))
        ((shiftHom p (p + q) 0 (by omega)).toOrderHom x)
      have h2 := δ_cases j.castSucc x
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        shiftHom_apply, finCongr_apply, Fin.val_cast, Fin.val_castAdd,
        Fin.val_castSucc] at h1 h2 ⊢
      omega
  have e2 : ∀ j : Fin (p + 1),
      shiftHom q (p + q) p (by omega) ≫ SimplexCategory.δ
        (finCongr hpq (Fin.castAdd (q + 1) j)) =
      shiftHom q (p + q + 1) (p + 1) (by omega) :=
    fun j => hom_ext' fun x => by
      have h1 := δ_cases (finCongr hpq (Fin.castAdd (q + 1) j))
        ((shiftHom q (p + q) p (by omega)).toOrderHom x)
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        shiftHom_apply, finCongr_apply, Fin.val_cast, Fin.val_castAdd] at h1 ⊢
      omega
  have e3 : ∀ j : Fin (q + 1),
      shiftHom p (p + q) 0 (by omega) ≫ SimplexCategory.δ
        (finCongr hpq (Fin.natAdd (p + 1) j)) =
      shiftHom p (p + q + 1) 0 (by omega) :=
    fun j => hom_ext' fun x => by
      have h1 := δ_cases (finCongr hpq (Fin.natAdd (p + 1) j))
        ((shiftHom p (p + q) 0 (by omega)).toOrderHom x)
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        shiftHom_apply, finCongr_apply, Fin.val_cast, Fin.val_natAdd] at h1 ⊢
      omega
  have e4 : ∀ j : Fin (q + 1),
      shiftHom q (p + q) p (by omega) ≫ SimplexCategory.δ
        (finCongr hpq (Fin.natAdd (p + 1) j)) =
      SimplexCategory.δ j.succ ≫ shiftHom (q + 1) (p + q + 1) p (by omega) :=
    fun j => hom_ext' fun x => by
      have h1 := δ_cases (finCongr hpq (Fin.natAdd (p + 1) j))
        ((shiftHom q (p + q) p (by omega)).toOrderHom x)
      have h2 := δ_cases j.succ x
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        shiftHom_apply, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
        Fin.val_succ] at h1 h2 ⊢
      omega
  simp only [e1, e2, e3, e4]
  simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last, Fin.val_zero, pow_zero, one_smul]
    at hA hB
  have hA' := congrArg (fun w => m w (β q ((toSSet.obj B).map
    (shiftHom q (p + q + 1) (p + 1) (by omega)).op b))) (eq_neg_of_add_eq_zero_left hA)
  rw [add_comm] at hB
  have hB' := congrArg (m (α p ((toSSet.obj A).map (shiftHom p (p + q + 1) 0 (by omega)).op a)))
    (eq_neg_of_add_eq_zero_left hB)
  simp only [op_comp, Functor.map_comp, comp_apply, map_sum, map_zsmul,
    AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, pow_succ, mul_neg, mul_one, neg_smul,
    neg_neg, Finset.sum_neg_distrib, map_neg, neg_inj] at hA' hB'
  simp only [op_comp, Functor.map_comp, comp_apply, hA', pow_add, pow_succ, mul_neg, mul_one,
    neg_mul, neg_smul, mul_smul, Finset.sum_neg_distrib, ← Finset.smul_sum, hB', add_neg_cancel]

end Cross

/-- Characterisation: `M(0, 3)` has empty boundary if there are no surfaces of genus `0` with one or
two points, as for stable curves (a three-pointed sphere has no degeneration). -/
theorem boundary_zero_three (G : ModularGluingData.{u}) (h₁ : IsEmpty (G.space 0 1))
    (h₂ : IsEmpty (G.space 0 2)) : G.boundary 0 3 = ∅ := by
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hz
  simp only [ModularGluingData.boundary, Set.mem_union, Set.mem_iUnion, Set.mem_range] at hz
  rcases hz with ⟨g₁, n₁, g₂, n₂, h, h', σ, ⟨x₁, x₂⟩, -⟩ | ⟨g', h, σ, -⟩
  · obtain ⟨rfl, rfl⟩ : g₁ = 0 ∧ g₂ = 0 := by omega
    obtain rfl | rfl | rfl | rfl : n₁ = 0 ∨ n₁ = 1 ∨ n₁ = 2 ∨ n₁ = 3 := by omega
    · exact h₁.false x₁
    · exact h₂.false x₁
    · obtain rfl : n₂ = 1 := by omega
      exact h₂.false x₂
    · obtain rfl : n₂ = 0 := by omega
      exact h₁.false x₂
  · omega

/-- Characterisation: every surface with a node, glued from two surfaces or from one, lies in the
boundary, in every genus and with every number of labels. -/
theorem range_glue_subset_boundary (G : ModularGluingData.{u}) (g n : ℕ) :
    (∀ (g₁ n₁ g₂ n₂ : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n),
      Set.range (G.glueSep h h') ⊆ G.boundary g n) ∧
      ∀ (g' : ℕ) (h : g' + 1 = g), Set.range (G.glueNonsep (n := n) h) ⊆ G.boundary g n := by
  have key : ∀ x : G.space g n, G.relabel (g := g) (1 : Equiv.Perm (Fin n)) x = x := fun x => by
    rw [G.relabel_one]
    rfl
  refine ⟨fun g₁ n₁ g₂ n₂ h h' => ?_, fun g' h => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact Or.inl (Set.mem_iUnion.2 ⟨g₁, Set.mem_iUnion.2 ⟨n₁, Set.mem_iUnion.2 ⟨g₂,
      Set.mem_iUnion.2 ⟨n₂, Set.mem_iUnion.2 ⟨h, Set.mem_iUnion.2 ⟨h', Set.mem_iUnion.2
        ⟨1, x, key _⟩⟩⟩⟩⟩⟩⟩)
  · rintro _ ⟨x, rfl⟩
    exact Or.inr (Set.mem_iUnion.2 ⟨g', Set.mem_iUnion.2 ⟨h, Set.mem_iUnion.2 ⟨1, x, key _⟩⟩⟩)

/-- Characterisation: the boundary of any gluing data is `Sₙ`-invariant. -/
theorem image_relabel_boundary (D : ModularGluingData.{u}) (g n : ℕ)
    (σ : Equiv.Perm (Fin n)) : D.relabel (g := g) σ '' D.boundary g n = D.boundary g n := by
  have key : ∀ (τ : Equiv.Perm (Fin n)) (y : D.space g n),
      D.relabel σ (D.relabel τ y) = D.relabel (σ * τ) y := fun τ y => by
    rw [D.relabel_mul]; rfl
  ext z
  simp only [ModularGluingData.boundary, Set.mem_image, Set.mem_union, Set.mem_iUnion,
    Set.mem_range]
  constructor
  · rintro ⟨x, ⟨g₁, n₁, g₂, n₂, h, h', τ, y, rfl⟩ | ⟨g', h, τ, y, rfl⟩, rfl⟩
    · exact Or.inl ⟨g₁, n₁, g₂, n₂, h, h', σ * τ, y, (key τ _).symm⟩
    · exact Or.inr ⟨g', h, σ * τ, y, (key τ _).symm⟩
  · rintro (⟨g₁, n₁, g₂, n₂, h, h', τ, y, rfl⟩ | ⟨g', h, τ, y, rfl⟩)
    · refine ⟨_, Or.inl ⟨g₁, n₁, g₂, n₂, h, h', σ⁻¹ * τ, y, rfl⟩, ?_⟩
      rw [ConcreteCategory.comp_apply, key, mul_inv_cancel_left]; rfl
    · refine ⟨_, Or.inr ⟨g', h, σ⁻¹ * τ, y, rfl⟩, ?_⟩
      rw [ConcreteCategory.comp_apply, key, mul_inv_cancel_left]; rfl

/-- Degenerate case: where there are no surfaces, as for unstable `(g, n)` on the Deligne–Mumford
spaces, a theory has no component. -/
theorem cochain_eq_zero {G : ModularGluingData.{u}} (F : CohomologicalFieldTheory G K V)
    (g n k : ℕ) [h : IsEmpty (G.space g n)] : F.cochain g n k = 0 := by
  funext σ
  exact (h.false ((TopCat.toSSetObjEquiv _ _ σ) (Classical.arbitrary _))).elim

/-- Pullback along a composite. -/
theorem pullCochain_comp {W : Type*} [AddCommGroup W] {X Y Z : TopCat.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) (k : ℕ) (c : Z.SimplexCochain W k) :
    pullCochain W (f ≫ g) k c = pullCochain W f k (pullCochain W g k c) := by
  funext s; simp only [TopCat.pullCochain, Functor.map_comp, NatTrans.comp_app, types_comp_apply]

/-- Pullback maps coboundaries to coboundaries. -/
theorem pullCochain_mem_coboundaries {W : Type*} [AddCommGroup W] {X Y : TopCat.{u}}
    (f : X ⟶ Y) (k : ℕ) {c : Y.SimplexCochain W k} (hc : c ∈ Y.singularCoboundaries W k) :
    pullCochain W f k c ∈ X.singularCoboundaries W k := by
  rcases k with _ | k
  · have hc : c = 0 := hc
    subst hc; exact zero_mem _
  · obtain ⟨b, rfl⟩ := hc
    refine ⟨pullCochain W f k b, funext fun s => ?_⟩
    simp only [TopCat.singularCoboundary, TopCat.pullCochain, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, SimplicialObject.δ, NatTrans.naturality_apply]

/-- Permuting the arguments pointwise maps coboundaries to coboundaries. -/
theorem domDomCongr_mem_coboundaries {X : TopCat.{u}} {n k : ℕ} (σ : Equiv.Perm (Fin n))
    {c : X.SimplexCochain (MultilinearMap K (fun _ : Fin n => V) K) k}
    (hc : c ∈ X.singularCoboundaries _ k) :
    (fun s => (c s).domDomCongr σ) ∈ X.singularCoboundaries _ k := by
  rcases k with _ | k
  · have hc : c = 0 := hc
    subst hc
    exact mem_of_eq_zero (funext fun s => by ext; rfl)
  · obtain ⟨b, rfl⟩ := hc
    refine ⟨fun s => (b s).domDomCongr σ, funext fun s => ?_⟩
    ext v
    simp only [TopCat.singularCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      MultilinearMap.domDomCongr_apply, sum_apply, smul_apply]

/-- A `0`-cocycle on a path-connected space is constant. -/
theorem singularCocycles_zero_apply_eq {X : TopCat.{u}} [PathConnectedSpace X] {W : Type*}
    [AddCommGroup W] {c : X.SimplexCochain W 0} (hc : c ∈ X.singularCocycles W 0)
    (s t : (toSSet.obj X) _⦋0⦌) : c s = c t := by
  obtain ⟨x, rfl⟩ := toSSetObj₀Equiv.symm.surjective s
  obtain ⟨y, rfl⟩ := toSSetObj₀Equiv.symm.surjective t
  have h := congrFun ((AddMonoidHom.mem_ker).1 hc)
    (toSSetObj₁Equiv.symm (pathEquiv.symm (PathConnectedSpace.somePath x y)).hom)
  simp only [singularCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Pi.zero_apply] at h
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.succ_zero_eq_one, Fin.val_one, pow_one,
    neg_smul, add_zero, δ_zero_toSSetObj₁Equiv.symm, δ_one_toSSetObj₁Equiv.symm, TopCat.Path.hom₀,
    TopCat.Path.hom₁] at h
  rw [← sub_eq_add_neg, sub_eq_zero] at h
  exact h.symm

/-- Characterisation: the genus-0 three-point degree-0 class is `S₃`-symmetric if `M(0, 3)` is
path-connected, like the point `M̄_{0,3}`. -/
theorem threePoint_symm {G : ModularGluingData.{u}} [PathConnectedSpace (G.space 0 3)]
    (F : CohomologicalFieldTheory G K V) (s : (toSSet.obj (G.space 0 3)) _⦋0⦌)
    (σ : Equiv.Perm (Fin 3)) (w : Fin 3 → V) :
    F.cochain 0 3 0 s (w ∘ σ) = F.cochain 0 3 0 s w := by
  have h := F.relabel_sub_mem 0 3 0 σ
  rw [singularCoboundaries_zero, AddSubgroup.mem_bot, sub_eq_zero] at h
  have h2 := DFunLike.congr_fun (congrFun h s) w
  simp only [TopCat.pullCochain, MultilinearMap.domDomCongr_apply] at h2
  rw [singularCocycles_zero_apply_eq (F.cochain_mem 0 3 0) _ s] at h2
  exact h2.symm

/-- Characterisation: factorisation at every boundary divisor `D_S`. Pulled back along the
separating gluing followed by any relabelling `σ`, `Ω_{g,n}` is, up to coboundaries, the
contracted cross product with its arguments permuted by `σ`. -/
theorem glueSep_relabel_sub_mem {G : ModularGluingData.{u}} (F : CohomologicalFieldTheory G K V)
    {g n g₁ n₁ g₂ n₂ : ℕ} (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    pullCochain _ (G.glueSep h h' ≫ G.relabel σ) k (F.cochain g n k) -
      (fun s => (crossCochain (fun f₁ f₂ => ∑ i, ((LinearMap.mul' K K).compMultilinearMap
          ((f₁.evalLast (F.copairing i).1).domCoprod
            (f₂.evalLast (F.copairing i).2))).domDomCongr
          (finSumFinEquiv.trans (finCongr h')))
        (F.cochain g₁ (n₁ + 1)) (F.cochain g₂ (n₂ + 1)) k s).domDomCongr σ) ∈
      singularCoboundaries _ _ k := by
  have e : pullCochain _ (G.glueSep h h' ≫ G.relabel σ) k (F.cochain g n k) -
      (fun s => (crossCochain (fun f₁ f₂ => ∑ i, ((LinearMap.mul' K K).compMultilinearMap
          ((f₁.evalLast (F.copairing i).1).domCoprod
            (f₂.evalLast (F.copairing i).2))).domDomCongr
          (finSumFinEquiv.trans (finCongr h')))
        (F.cochain g₁ (n₁ + 1)) (F.cochain g₂ (n₂ + 1)) k s).domDomCongr σ) =
      pullCochain _ (G.glueSep h h') k (pullCochain _ (G.relabel σ) k (F.cochain g n k) -
        fun s => (F.cochain g n k s).domDomCongr σ) +
      fun s => ((pullCochain _ (G.glueSep h h') k (F.cochain g n k) -
        crossCochain (fun f₁ f₂ => ∑ i, ((LinearMap.mul' K K).compMultilinearMap
          ((f₁.evalLast (F.copairing i).1).domCoprod
            (f₂.evalLast (F.copairing i).2))).domDomCongr
          (finSumFinEquiv.trans (finCongr h')))
        (F.cochain g₁ (n₁ + 1)) (F.cochain g₂ (n₂ + 1)) k) s).domDomCongr σ := by
    rw [pullCochain_comp]
    funext s; ext v
    simp only [TopCat.pullCochain, Pi.sub_apply, Pi.add_apply, sub_apply,
      add_apply, MultilinearMap.domDomCongr_apply]
    abel
  rw [e]
  exact add_mem (pullCochain_mem_coboundaries _ _ (F.relabel_sub_mem g n k σ))
    (domDomCongr_mem_coboundaries σ (F.glueSep_sub_mem h h' k))

/-- The quantum product of the TQFT of `(ℚ, θ = 2 · id)` is the multiplication of `ℚ`
(not `2ab`: the third index is raised by `η⁻¹`). -/
theorem quantumProduct_lineTQFT (s : (toSSet.obj (pointData.space 0 3)) _⦋0⦌) (a b : ℚ) :
    lineTQFT.quantumProduct s ![a, b] = a * b := by
  simp only [CohomologicalFieldTheory.quantumProduct, sum_apply, MultilinearMap.smulRight_apply,
    MultilinearMap.evalLast_apply]
  show ∑ _i : Fin 1, _ = _
  rw [Fin.sum_univ_one]
  simp only [Nat.reduceAdd, lineTQFT, one_div, lineCochain, ↓reduceIte, lineCoeff,
    CharP.cast_eq_zero, sub_zero, zpow_ofNat, pow_one, Fin.isValue, Matrix.Fin.snoc_vecCons,
    Matrix.Fin.snoc_vecEmpty, smul_apply, MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_castSucc,
    Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, Fin.castSucc_zero,
    Matrix.cons_val_zero, Fin.reduceLast, Fin.castSucc_one, Matrix.cons_val_one, Matrix.cons_val,
    mul_one, smul_eq_mul]
  ring

/-- Characterisation: the quantum product is commutative if `M(0, 3)` is path-connected. -/
theorem quantumProduct_comm {G : ModularGluingData.{u}} [PathConnectedSpace (G.space 0 3)]
    (F : CohomologicalFieldTheory G K V) (s : (toSSet.obj (G.space 0 3)) _⦋0⦌) (a b : V) :
    F.quantumProduct s ![a, b] = F.quantumProduct s ![b, a] := by
  simp only [CohomologicalFieldTheory.quantumProduct, sum_apply,
    MultilinearMap.smulRight_apply, MultilinearMap.evalLast_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← threePoint_symm F s (Equiv.swap 0 1) (Fin.snoc ![a, b] (F.copairing i).1)]
  congr 2
  funext j
  fin_cases j <;> rfl

/-- Characterisation: the quantum product raises the last index,
`η(a ∗ b, c) = Ω⁰_{0,3}(a, b, c)`. -/
theorem pairing_quantumProduct {G : ModularGluingData.{u}} (F : CohomologicalFieldTheory G K V)
    (s : (toSSet.obj (G.space 0 3)) _⦋0⦌) (a b c : V) :
    F.pairing (F.quantumProduct s ![a, b]) c = F.cochain 0 3 0 s ![a, b, c] := by
  have hc : ![a, b, c] = Fin.snoc ![a, b] c := by
    funext j; fin_cases j <;> rfl
  conv_rhs => rw [hc, ← copairing_spec_swap F c, ← MultilinearMap.curryRight_apply, map_sum]
  simp only [CohomologicalFieldTheory.quantumProduct, sum_apply,
    MultilinearMap.smulRight_apply, MultilinearMap.evalLast_apply, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, MultilinearMap.curryRight_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [F.pairing_comm, mul_comm]

/-- Characterisation (WDVV in degree `0`): the quantum product is associative if `M(0, 3)` and
`M(0, 4)` are path-connected, like `M̄_{0,3}` and `M̄_{0,4}`. `Ω⁰_{0,4}` is a `0`-cocycle, hence
constant, so the relabelling field makes it invariant under `finRotate 4`; at a boundary point the
separating field gives `Ω⁰_{0,4}(a, b, c, d) = η(c ∗ d, a ∗ b)`, hence
`η((a ∗ b) ∗ c, d) = η(a ∗ (b ∗ c), d)`. -/
theorem quantumProduct_assoc {G : ModularGluingData.{u}} [PathConnectedSpace (G.space 0 3)]
    [PathConnectedSpace (G.space 0 4)] (F : CohomologicalFieldTheory G K V)
    (s : (toSSet.obj (G.space 0 3)) _⦋0⦌) (a b c : V) :
    F.quantumProduct s ![F.quantumProduct s ![a, b], c] =
      F.quantumProduct s ![a, F.quantumProduct s ![b, c]] := by
  have hΩ : ∀ t, F.cochain 0 3 0 t = F.cochain 0 3 0 s := fun t =>
    singularCocycles_zero_apply_eq (F.cochain_mem 0 3 0) t s
  have snoc2 : ∀ x y z : V, (Fin.snoc ![x, y] z : Fin 3 → V) = ![x, y, z] := fun x y z => by
    funext j; fin_cases j <;> rfl
  have rot3 : ∀ x y z : V, F.cochain 0 3 0 s ![x, y, z] = F.cochain 0 3 0 s ![z, x, y] :=
    fun x y z => by
      rw [← threePoint_symm F s (finRotate 3) ![z, x, y]]
      congr 1; funext j; fin_cases j <;> rfl
  let p : (toSSet.obj (TopCat.of (G.space 0 (2 + 1) × G.space 0 (2 + 1)))) _⦋0⦌ :=
    toSSetObj₀Equiv.symm (toSSetObj₀Equiv s, toSSetObj₀Equiv s)
  let t₀ : (toSSet.obj (G.space 0 4)) _⦋0⦌ :=
    (toSSet.map (G.glueSep (g₁ := 0) (g₂ := 0) (n₁ := 2) (n₂ := 2) rfl rfl)).app (op ⦋0⦌) p
  have hsep : ∀ v : Fin 4 → V, F.cochain 0 4 0 t₀ v = ∑ i,
      F.cochain 0 3 0 s (Fin.snoc (fun j => v (Fin.castAdd 2 j)) (F.copairing i).1) *
        F.cochain 0 3 0 s (Fin.snoc (fun j => v (Fin.natAdd 2 j)) (F.copairing i).2) := by
    intro v
    have h := F.glueSep_sub_mem (g := 0) (g₁ := 0) (g₂ := 0) (n₁ := 2) (n₂ := 2) rfl rfl 0
    rw [singularCoboundaries_zero, AddSubgroup.mem_bot, sub_eq_zero] at h
    have h2 := DFunLike.congr_fun (congrFun h p) v
    simp only [TopCat.pullCochain, TopCat.crossCochain, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, Fin.val_zero, Nat.sub_zero, Nat.reduceAdd, hΩ, sum_apply,
      MultilinearMap.domDomCongr_apply, LinearMap.compMultilinearMap_apply,
      MultilinearMap.domCoprod_apply, LinearMap.mul'_apply, MultilinearMap.evalLast_apply,
      Equiv.trans_apply, finCongr_apply] at h2
    exact h2
  have hrot : ∀ v : Fin 4 → V,
      F.cochain 0 4 0 t₀ (v ∘ finRotate 4) = F.cochain 0 4 0 t₀ v := by
    intro v
    have h := F.relabel_sub_mem 0 4 0 (finRotate 4)
    rw [singularCoboundaries_zero, AddSubgroup.mem_bot, sub_eq_zero] at h
    have h2 := DFunLike.congr_fun (congrFun h t₀) v
    simp only [TopCat.pullCochain, MultilinearMap.domDomCongr_apply] at h2
    rw [singularCocycles_zero_apply_eq (F.cochain_mem 0 4 0) _ t₀] at h2
    exact h2.symm
  have hl : ∀ w₀ w₁ w₂ w₃ : V,
      (fun j : Fin 2 => ![w₀, w₁, w₂, w₃] (Fin.castAdd 2 j)) = ![w₀, w₁] :=
    fun _ _ _ _ => by funext j; fin_cases j <;> rfl
  have hr : ∀ w₀ w₁ w₂ w₃ : V,
      (fun j : Fin 2 => ![w₀, w₁, w₂, w₃] (Fin.natAdd 2 j)) = ![w₂, w₃] :=
    fun _ _ _ _ => by funext j; fin_cases j <;> rfl
  have hQ : ∀ x y : V, F.quantumProduct s ![x, y] =
      ∑ i, F.cochain 0 3 0 s (Fin.snoc ![x, y] (F.copairing i).1) • (F.copairing i).2 :=
    fun x y => by
      simp only [CohomologicalFieldTheory.quantumProduct, sum_apply,
        MultilinearMap.smulRight_apply, MultilinearMap.evalLast_apply]
  have h4 : ∀ w₀ w₁ w₂ w₃ : V, F.cochain 0 4 0 t₀ ![w₀, w₁, w₂, w₃] =
      F.pairing (F.quantumProduct s ![w₂, w₃]) (F.quantumProduct s ![w₀, w₁]) := by
    intro w₀ w₁ w₂ w₃
    rw [hsep, hl, hr, hQ w₀ w₁, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, pairing_quantumProduct]
    simp only [snoc2]
  have hd : ∀ d, F.pairing (F.quantumProduct s ![F.quantumProduct s ![a, b], c]) d =
      F.pairing (F.quantumProduct s ![a, F.quantumProduct s ![b, c]]) d := by
    intro d
    have e : F.cochain 0 4 0 t₀ ![b, c, d, a] = F.cochain 0 4 0 t₀ ![a, b, c, d] := by
      rw [← hrot ![a, b, c, d]]; congr 1; funext j; fin_cases j <;> rfl
    rw [h4, h4, pairing_quantumProduct, pairing_quantumProduct] at e
    rw [pairing_quantumProduct, pairing_quantumProduct, rot3 a, ← rot3 c d]
    exact e.symm
  calc _ = ∑ i, F.pairing (F.quantumProduct s ![F.quantumProduct s ![a, b], c])
        (F.copairing i).1 • (F.copairing i).2 := (F.copairing_spec _).symm
    _ = ∑ i, F.pairing (F.quantumProduct s ![a, F.quantumProduct s ![b, c]])
        (F.copairing i).1 • (F.copairing i).2 := by simp only [hd]
    _ = _ := F.copairing_spec _

/-- The Frobenius pairing `η(v, w) = v₁ w₁ + v₂ w₂ = t(v w)` of `(ℚ × ℚ, t(a, b) = a + b)`. -/
def prodPairing : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ) +
    (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.snd ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)

/-- The values of `prodPairing`. -/
theorem prodPairing_apply (v w : ℚ × ℚ) : prodPairing v w = v.1 * w.1 + v.2 * w.2 := by
  simp only [prodPairing, LinearMap.add_apply, add_apply, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply', LinearMap.fst_apply, LinearMap.snd_apply]

/-- The two idempotents `e₁ = (1, 0)`, `e₂ = (0, 1)` of `ℚ × ℚ`; the copairing is
`η⁻¹ = e₁ ⊗ e₁ + e₂ ⊗ e₂`. -/
def idem : Fin 2 → ℚ × ℚ := ![(1, 0), (0, 1)]

/-- `e₁ = (1, 0)`. -/
theorem idem_zero : idem 0 = (1, 0) := rfl

/-- `e₂ = (0, 1)`. -/
theorem idem_one : idem 1 = (0, 1) := rfl

/-- The `n`-point correlator `t(v₁ ⋯ vₙ) = ∏ᵢ (vᵢ)₁ + ∏ᵢ (vᵢ)₂` of `(ℚ × ℚ, t = sum)`. -/
def prodMul (n : ℕ) : MultilinearMap ℚ (fun _ : Fin n => ℚ × ℚ) ℚ :=
  (MultilinearMap.mkPiAlgebra ℚ (Fin n) ℚ).compLinearMap (fun _ => LinearMap.fst ℚ ℚ ℚ) +
    (MultilinearMap.mkPiAlgebra ℚ (Fin n) ℚ).compLinearMap (fun _ => LinearMap.snd ℚ ℚ ℚ)

/-- The values of `prodMul`. -/
theorem prodMul_apply (n : ℕ) (v : Fin n → ℚ × ℚ) :
    prodMul n v = ∏ i, (v i).1 + ∏ i, (v i).2 := by
  simp only [prodMul, add_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, LinearMap.fst_apply, LinearMap.snd_apply]

/-- `Sₙ`-invariance of the correlators (commutativity of `ℚ × ℚ`). -/
theorem prodMul_domDomCongr (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (prodMul n).domDomCongr σ = prodMul n := by
  refine MultilinearMap.ext fun v => ?_
  rw [MultilinearMap.domDomCongr_apply, prodMul_apply, prodMul_apply]
  exact congrArg₂ (· + ·) (Equiv.prod_comp σ fun i => (v i).1)
    (Equiv.prod_comp σ fun i => (v i).2)

/-- The non-separating gluing identity in degree `0`: contracting two slots of the
`(n + 2)`-point correlator with `η⁻¹` gives the `n`-point correlator (handle element `e = 1`). -/
theorem prodMul_nonsep (n : ℕ) :
    ∑ i : Fin 2, ((prodMul (n + 2)).evalLast (idem i)).evalLast (idem i) = prodMul n := by
  refine MultilinearMap.ext fun v => ?_
  simp only [sum_apply, add_apply, MultilinearMap.evalLast_apply, prodMul_apply,
    Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.sum_univ_two, idem_zero,
    idem_one]
  ring

/-- The separating gluing identity in degree `0`: the `η⁻¹`-contracted product of the
`(n₁ + 1)`- and `(n₂ + 1)`-point correlators is the `(n₁ + n₂)`-point correlator. -/
theorem prodMul_sep (n₁ n₂ : ℕ) :
    ∑ i : Fin 2, ((LinearMap.mul' ℚ ℚ).compMultilinearMap
        (((prodMul (n₁ + 1)).evalLast (idem i)).domCoprod
          ((prodMul (n₂ + 1)).evalLast (idem i)))).domDomCongr finSumFinEquiv =
      prodMul (n₁ + n₂) := by
  refine MultilinearMap.ext fun v => ?_
  rw [prodMul_apply, Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [sum_apply, add_apply, MultilinearMap.domDomCongr_apply,
    LinearMap.compMultilinearMap_apply, MultilinearMap.domCoprod_apply, LinearMap.mul'_apply,
    MultilinearMap.evalLast_apply, prodMul_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.sum_univ_two,
    idem_zero, idem_one]
  ring

/-- The correlators of `(ℚ × ℚ, t = sum)` as constant degree-`0` cochains on any gluing datum,
zero in positive degree. -/
def prodCochain (G : ModularGluingData.{u}) (g n k : ℕ) :
    (G.space g n).SimplexCochain (MultilinearMap ℚ (fun _ : Fin n => ℚ × ℚ) ℚ) k :=
  fun _ => if k = 0 then prodMul n else 0

/-- The 2d TQFT of the split Frobenius algebra `(ℚ × ℚ, t(a, b) = a + b)` as a degree-zero
cohomological field theory over an arbitrary gluing datum `G` (rank `2`: two idempotents). -/
def prodCohFT (G : ModularGluingData.{u}) : CohomologicalFieldTheory G ℚ (ℚ × ℚ) where
  pairing := prodPairing
  pairing_comm v w := by rw [prodPairing_apply, prodPairing_apply]; ring
  rank := 2
  copairing i := (idem i, idem i)
  copairing_spec v := by
    rw [Fin.sum_univ_two, Prod.ext_iff]
    simp only [prodPairing_apply, idem_zero, idem_one, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    constructor <;> ring
  cochain := prodCochain G
  cochain_mem g n k := by
    refine AddMonoidHom.mem_ker.2 (funext fun σ => ?_)
    rcases k with _ | k
    · simp only [Nat.reduceAdd, singularCoboundary, Int.reduceNeg, Fin.sum_univ_two, Fin.isValue,
        Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_smul, Nat.mod_succ, pow_one, neg_smul,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, prodCochain, ↓reduceIte, add_neg_cancel,
        Pi.zero_apply]
    · simp only [singularCoboundary, Int.reduceNeg, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        prodCochain, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, smul_zero,
        Finset.sum_const_zero, Pi.zero_apply]
  relabel_sub_mem g n k σ := by
    refine mem_of_eq_zero (funext fun s => ?_)
    rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    rcases k with _ | k
    · simp only [pullCochain, prodCochain, ↓reduceIte]
      exact (prodMul_domDomCongr n σ).symm
    · refine MultilinearMap.ext fun v => ?_
      simp only [pullCochain, prodCochain, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, zero_apply, MultilinearMap.domDomCongr_apply]
  glueSep_sub_mem := by
    intro g n g₁ n₁ g₂ n₂ h h' k
    subst h h'
    refine mem_of_eq_zero (funext fun σ => ?_)
    rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    rcases k with _ | k
    · simp only [pullCochain, prodCochain, ↓reduceIte, crossCochain, Nat.reduceAdd,
        Fin.sum_univ_one, Fin.val_eq_zero, Fin.isValue, tsub_self, Nat.sub_zero, finCongr_refl,
        Equiv.trans_refl]
      exact (prodMul_sep n₁ n₂).symm
    · simp only [TopCat.pullCochain, TopCat.crossCochain]
      rw [Finset.sum_eq_zero]
      · simp only [prodCochain, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      · intro p _
        refine MultilinearMap.ext fun v => ?_
        by_cases hp : (p : ℕ) = 0
        · simp only [finCongr_refl, Equiv.trans_refl, prodCochain, hp, Nat.sub_zero,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sum_apply,
            MultilinearMap.domDomCongr_apply, LinearMap.compMultilinearMap_apply,
            MultilinearMap.domCoprod_apply, MultilinearMap.evalLast_apply, zero_apply,
            TensorProduct.tmul_zero, map_zero, Finset.sum_const_zero]
        · simp only [finCongr_refl, Equiv.trans_refl, prodCochain, hp, ↓reduceIte, sum_apply,
            MultilinearMap.domDomCongr_apply, LinearMap.compMultilinearMap_apply,
            MultilinearMap.domCoprod_apply, MultilinearMap.evalLast_apply, zero_apply,
            TensorProduct.zero_tmul, map_zero, Finset.sum_const_zero]
  glueNonsep_sub_mem := by
    intro g n g' h k
    refine mem_of_eq_zero (funext fun σ => ?_)
    rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    rcases k with _ | k
    · simp only [pullCochain, prodCochain, ↓reduceIte]
      exact (prodMul_nonsep n).symm
    · refine MultilinearMap.ext fun v => ?_
      simp only [pullCochain, prodCochain, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, sum_apply, MultilinearMap.evalLast_apply, zero_apply, Finset.sum_const_zero]

/-- Rank two: the 2d TQFT of the split semisimple Frobenius algebra
`(ℚ × ℚ, t(a, b) = a + b)` as a cohomological field theory over the one-point gluing datum —
the degree-zero part of a CohFT (Teleman §1.15: the `H⁰` component is the TQFT), with state
space `ℚ × ℚ` of dimension two, pairing `η(v, w) = v₁w₁ + v₂w₂`, copairing
`e₁ ⊗ e₁ + e₂ ⊗ e₂` and correlators `Ω_{g,n}(v) = ∏ᵢ (vᵢ)₁ + ∏ᵢ (vᵢ)₂`. Catalogue: qt-def-cohomological-field-theory-cohft. -/
def prodTQFT : CohomologicalFieldTheory pointData ℚ (ℚ × ℚ) := prodCohFT pointData

/-- `prodTQFT` has rank two (two terms in the copairing). -/
theorem prodTQFT_rank : prodTQFT.rank = 2 := rfl

/-- The pairing of `prodTQFT` is the trace form `t(vw)` of `ℚ × ℚ`. -/
theorem prodTQFT_pairing_apply (v w : ℚ × ℚ) : prodTQFT.pairing v w = v.1 * w.1 + v.2 * w.2 :=
  prodPairing_apply v w

/-- The idempotents are orthogonal and of trace one: `prodTQFT` is semisimple of rank two, not
the one-label theory. -/
theorem prodTQFT_idem_orthogonal :
    prodTQFT.pairing (idem 0) (idem 1) = 0 ∧ prodTQFT.pairing (idem 0) (idem 0) = 1 := by
  rw [prodTQFT_pairing_apply, prodTQFT_pairing_apply, idem_zero, idem_one]; norm_num

/-- The degree-zero correlators of `prodTQFT` are `t(v₁ ⋯ vₙ) = ∏ᵢ (vᵢ)₁ + ∏ᵢ (vᵢ)₂`,
independent of the genus (handle element `e = e₁ + e₂ = 1`). -/
theorem prodTQFT_cochain_apply (g n : ℕ) (s : (toSSet.obj (pointData.space g n)) _⦋0⦌)
    (v : Fin n → ℚ × ℚ) : prodTQFT.cochain g n 0 s v = ∏ i, (v i).1 + ∏ i, (v i).2 := by
  simp only [prodTQFT, prodCohFT, prodCochain, ↓reduceIte, prodMul_apply]

/-- The quantum product of `prodTQFT` is the multiplication of `ℚ × ℚ`
(componentwise), as for every 2d TQFT viewed as a degree-zero CohFT. -/
theorem prodTQFT_quantumProduct (s : (toSSet.obj (pointData.space 0 3)) _⦋0⦌) (a b : ℚ × ℚ) :
    prodTQFT.quantumProduct s ![a, b] = a * b := by
  have snoc2 : ∀ x : ℚ × ℚ, (Fin.snoc ![a, b] x : Fin 3 → ℚ × ℚ) = ![a, b, x] := fun x => by
    funext j; fin_cases j <;> rfl
  simp only [CohomologicalFieldTheory.quantumProduct, prodTQFT, prodCohFT, prodCochain,
    ↓reduceIte, sum_apply, MultilinearMap.smulRight_apply, MultilinearMap.evalLast_apply, snoc2,
    prodMul_apply, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  show ∑ i : Fin 2, _ = _
  rw [Fin.sum_univ_two, Prod.ext_iff]
  simp only [idem_zero, idem_one, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Prod.fst_mul, Prod.snd_mul]
  constructor <;> ring

end CohomologicalFieldTheory.Sanity

/-
The labels of lines as cyclic multimodules in the category of vector spaces.
-/
import Canon.Lemmas.SharedLemmasB.SurfaceAlgebras
import Canon.Lemmas.DefectTQFT.RTDefect.SourceData
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Rotation

/-!
# The labels of lines in the category of vector spaces

The trivial Reshetikhin–Turaev defect theory is that of the ribbon category of finite-dimensional
vector spaces.  Its labels of lines are the cyclic multimodules in this category.

## Main definitions

* `DefectTQFT.LineMultimodule.toCyclic`: a label of a line as a cyclic multimodule.

## Main result

* `DefectTQFT.LineMultimodule.existsUnique_toCyclic`: every cyclic multimodule over a list of
  surfaces whose regions match comes from exactly one label.
-/

open CategoryTheory MonoidalCategory TensorCat
open SharedLemmasB.SurfaceAlgebras FurtherTheory.RTDefect
open scoped TensorProduct MonObj ModObj

noncomputable section

universe u

namespace DefectTQFT

namespace VectorSpaceLines

open RTDefect

variable {k : Type u} [Field k]

variable (k) in
/-- The ribbon category of finite-dimensional vector spaces, with the trivial twist. -/
abbrev vectorSpaces : LinearRibbonCat.{u + 1, u} k where
  Obj := FGModuleCat.{u} k
  twist := Iso.refl _
  isRibbon := isRibbon_refl_of_symmetric

/-- The algebra of a surface in the category of finite-dimensional vector spaces. -/
abbrev algebra (A : SurfaceAlgebra k) : Mon (FGModuleCat.{u} k) :=
  SourceSurface.algebra (B := vectorSpaces k) (toCategory A)

/-- The algebra of a sheet, or its opposite for a negative sheet. -/
abbrev signed (s : SurfaceAlgebra k × ℤˣ) : Mon (FGModuleCat.{u} k) :=
  signedAlgebra (vectorSpaces k) algebra s

/-- The opposite algebra has the same elements. -/
def toSigned (s : SurfaceAlgebra k × ℤˣ) : FGModuleCat.of k s.1.carrier ≅ (signed s).X :=
  eqToIso <| by
    obtain ⟨A, ε⟩ := s
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rfl

/-- Linear maps from an algebra to the endomorphisms of a space as morphisms of the category. -/
def actionEquiv (s : SurfaceAlgebra k × ℤˣ) (M : FGModuleCat.{u} k) :
    (s.1.carrier →ₗ[k] Module.End k M) ≃ ((signed s).X ⊗ M ⟶ M) where
  toFun ρ := (toSigned s).inv ▷ M ≫ ObjectProperty.homMk (ModuleCat.ofHom (TensorProduct.lift ρ))
  invFun f := TensorProduct.curry ((toSigned s).hom ▷ M ≫ f).hom.hom
  left_inv ρ := by
    dsimp only
    rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
    exact LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  right_inv f := by
    have h (g : (FGModuleCat.of k s.1.carrier ⊗ M : FGModuleCat.{u} k) ⟶ M) :
        ObjectProperty.homMk (ModuleCat.ofHom
          (TensorProduct.lift (TensorProduct.curry g.hom.hom))) = g :=
      ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))
    dsimp only
    rw [h, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

section

variable {M : FGModuleCat.{u} k} {s t : SurfaceAlgebra k × ℤˣ}
  {ρ : s.1.carrier →ₗ[k] Module.End k M} {σ : t.1.carrier →ₗ[k] Module.End k M}

theorem one_actionEquiv :
    η[(signed s).X] ▷ M ≫ actionEquiv s M ρ = (λ_ M).hom ↔ ρ 1 = 1 := by
  obtain ⟨A, ε⟩ := s
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
  · refine ⟨fun h => LinearMap.ext fun v => ?_, fun h => ObjectProperty.hom_ext _
      (ModuleCat.hom_ext (TensorProduct.ext' fun r v => ?_))⟩
    · have := congrArg (fun f => f.hom.hom ((1 : k) ⊗ₜ[k] v)) h
      change ρ (algebraMap k A.carrier 1) v = (1 : k) • v at this
      rwa [map_one, one_smul] at this
    · change ρ (algebraMap k A.carrier r) v = r • v
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h]
      rfl

theorem mul_actionEquiv : μ[(signed s).X] ▷ M ≫ actionEquiv s M ρ =
      (α_ _ _ M).hom ≫ _ ◁ actionEquiv s M ρ ≫ actionEquiv s M ρ ↔
    ∀ x y, ρ (x * y) = if s.2 = 1 then ρ x * ρ y else ρ y * ρ x := by
  obtain ⟨A, ε⟩ := s
  rcases Int.units_eq_one_or ε with rfl | rfl
  · refine ⟨fun h x y => LinearMap.ext fun v => ?_, fun h => ObjectProperty.hom_ext _
      (ModuleCat.hom_ext (TensorProduct.ext_threefold fun x y v => ?_))⟩
    · exact congrArg (fun f => f.hom.hom ((x ⊗ₜ[k] y) ⊗ₜ[k] v)) h
    · exact congrArg (· v) (h x y)
  · refine ⟨fun h x y => LinearMap.ext fun v => ?_, fun h => ObjectProperty.hom_ext _
      (ModuleCat.hom_ext (TensorProduct.ext_threefold fun x y v => ?_))⟩
    · exact congrArg (fun f => f.hom.hom ((y ⊗ₜ[k] x) ⊗ₜ[k] v)) h
    · exact congrArg (· v) (h y x)

theorem comm_actionEquiv : (signed t).X ◁ actionEquiv s M ρ ≫ actionEquiv t M σ =
      (α_ _ _ M).inv ≫ (β_ _ (signed s).X).hom ▷ M ≫ (α_ _ _ M).hom ≫
        _ ◁ actionEquiv t M σ ≫ actionEquiv s M ρ ↔ ∀ x y, Commute (ρ x) (σ y) := by
  obtain ⟨A, ε⟩ := s
  obtain ⟨B, δ⟩ := t
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl <;>
  · refine ⟨fun h x y => LinearMap.ext fun v => ?_, fun h => ObjectProperty.hom_ext _
      (ModuleCat.hom_ext (TensorProduct.ext_threefold' fun x y v => ?_))⟩
    · exact (congrArg (fun f => f.hom.hom (y ⊗ₜ[k] (x ⊗ₜ[k] v))) h).symm
    · exact (congrArg (· v) (h y x)).symm

theorem actionEquiv_comp {ρ σ : s.1.carrier →ₗ[k] Module.End k M} (g : M ⟶ M) :
    actionEquiv s M ρ ≫ g = _ ◁ g ≫ actionEquiv s M σ ↔
      ∀ a v, g.hom.hom (ρ a v) = σ a (g.hom.hom v) := by
  obtain ⟨A, ε⟩ := s
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
  · exact ⟨fun h a v => congrArg (fun f => f.hom.hom (a ⊗ₜ[k] v)) h, fun h =>
      ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun a v => h a v))⟩

/-- An action of the algebra of a sheet as an action in the category. -/
@[instance_reducible]
def place (ρ : s.1.carrier →ₗ[k] Module.End k M) (h₁ : ρ 1 = 1)
    (h₂ : ∀ x y, ρ (x * y) = if s.2 = 1 then ρ x * ρ y else ρ y * ρ x) :
    ModObj (signed s).X M where
  smul := actionEquiv s M ρ
  one_smul := one_actionEquiv.2 h₁
  mul_smul := mul_actionEquiv.2 h₂

theorem place_comp (e : t = s) {h₁ h₂ h₁' h₂'} (g : M ⟶ M)
    (h : ∀ a b, HEq a b → ∀ v, g.hom.hom (ρ a v) = σ b (g.hom.hom v)) :
    (place ρ h₁ h₂).smul ≫ g =
      _ ◁ g ≫ (e ▸ place σ h₁' h₂' : ModObj (signed s).X M).smul := by
  subst e
  exact (actionEquiv_comp g).2 fun a v => h a a HEq.rfl v

theorem symm_comp (e : t = s) {f : (signed s).X ⊗ M ⟶ M}
    {act : ∀ {a}, t = a → ModObj (signed a).X M} {g : M ⟶ M}
    (h : f ≫ g = _ ◁ g ≫ (act e).smul) (a b) (hab : HEq a b) (v) :
    g.hom.hom ((actionEquiv s M).symm f a v) =
      (actionEquiv t M).symm (act rfl).smul b (g.hom.hom v) := by
  subst e hab
  refine (actionEquiv_comp g).1 ?_ a v
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end

/-- In vector spaces an action that is taken once around the space is the action itself. -/
theorem turnedAction_eq_id (A M : (vectorSpaces k).Obj) :
    turnedAction (vectorSpaces k) (A := A) (M := M) = id := by
  funext f
  have h : (β_ A M).hom ≫ (β_ M A).hom = 𝟙 (A ⊗ M) :=
    SymmetricCategory.symmetry (C := FGModuleCat.{u} k) A M
  have h' : (vectorSpaces k).twist.hom.app A = 𝟙 A := rfl
  rw [turnedAction, reassoc_of% h, h']
  exact (congrArg (· ≫ f) (id_whiskerRight A M)).trans (Category.id_comp f)

variable {n : ℕ} {sheet : Fin n → SurfaceAlgebra k × ℤˣ}
  (M : CyclicMultimodule (vectorSpaces k) algebra sheet)

theorem cyclic_congr {p q : ℕ} (e : p = q) (hp hq h h') :
    M.rotation p hp h = M.rotation q hq h' := by
  subst e
  rfl

/-- The automorphism of any rotation that keeps the list. -/
def rotateBy (r : ℕ) (h : ∀ i, sheet ((finRotate n ^ r) i) = sheet i) : M.obj ≅ M.obj :=
  if hr : r % n ≤ n then M.rotation (r % n) hr (pow_eq_pow_mod r (finRotate_pow_size n) ▸ h)
  else Iso.refl M.obj

variable {M} in
theorem rotateBy_eq_refl {r : ℕ} (h) (hr : finRotate n ^ r = 1) :
    rotateBy M r h = Iso.refl M.obj := by
  rw [rotateBy]
  split_ifs with hn
  · rcases Nat.eq_zero_or_pos n with rfl | h0
    · rw [cyclic_congr M (Nat.le_zero.1 hn) _ le_rfl _ fun i => i.elim0, M.rotation_zero]
    · have : r % n = 0 := by
        have := val_finRotate_pow r (⟨0, h0⟩ : Fin n)
        rw [hr, Nat.zero_add] at this
        exact this.symm
      exact (cyclic_congr M this _ (Nat.zero_le n) _ fun _ => rfl).trans (M.rotation_zero _ _)
  · rfl

theorem rotateBy_eq_rotation {p : ℕ} (hp : p ≤ n) (h) : rotateBy M p h = M.rotation p hp h := by
  rcases hp.lt_or_eq with hlt | rfl
  · rw [rotateBy, dif_pos ((Nat.mod_le p n).trans hp), cyclic_congr M (Nat.mod_eq_of_lt hlt)]
  · rw [rotateBy_eq_refl _ (finRotate_pow_size p), M.rotation_full]
    rfl

variable {M} in
theorem rotateBy_add {r s : ℕ} (h h' h'') :
    rotateBy M (r + s) h'' = rotateBy M r h ≪≫ rotateBy M s h' := by
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · rw [rotateBy_eq_refl _ (Subsingleton.elim _ _), rotateBy_eq_refl _ (Subsingleton.elim _ _),
      rotateBy_eq_refl _ (Subsingleton.elim _ _), Iso.refl_trans]
  rw [rotateBy, rotateBy, rotateBy, dif_pos (Nat.mod_lt _ h0).le, dif_pos (Nat.mod_lt _ h0).le,
    dif_pos (Nat.mod_lt _ h0).le]
  generalize_proofs hrs gh'' hr gh hs gh'
  rcases lt_or_ge (r % n + s % n) n with hlt | hle
  · have e : (r + s) % n = r % n + s % n := by rw [Nat.add_mod, Nat.mod_eq_of_lt hlt]
    rw [cyclic_congr M e _ hlt.le _ (e ▸ gh''), M.rotation_add]
  · have e : (r + s) % n = r % n + s % n - n := by
      have := Nat.mod_lt r h0
      have := Nat.mod_lt s h0
      rw [Nat.add_mod, Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
    have e₁ : s % n = (n - r % n) + (r + s) % n := by omega
    have e₂ : r % n + (n - r % n) = n := by omega
    have h₁ : ∀ i, sheet ((finRotate n ^ (n - r % n)) i) = sheet i := fun i => by
      rw [← gh, ← Equiv.Perm.mul_apply, ← pow_add, e₂, finRotate_pow_size]
      rfl
    have h₂ : ∀ i, sheet ((finRotate n ^ n) i) = sheet i := by
      rw [finRotate_pow_size]
      exact fun _ => rfl
    rw [cyclic_congr M e₁ hs (e₁ ▸ hs) gh' (e₁ ▸ gh'), M.rotation_add _ _ (by omega) hrs _ h₁ gh'',
      ← Iso.trans_assoc, ← M.rotation_add _ _ hr _ e₂.le gh h₁ (e₂.symm ▸ h₂),
      cyclic_congr M e₂ _ le_rfl _ h₂, M.rotation_full]
    exact (Iso.refl_trans _).symm

end VectorSpaceLines

namespace LineMultimodule

open VectorSpaceLines

variable {k : Type u} [Field k]

/-- Rotations with one permutation have one automorphism. -/
theorem rotate_eq_of_pow_eq {x : LineMultimodule k} {r s : ℕ} (hr hs)
    (h : finRotate x.size ^ r = finRotate x.size ^ s) : x.rotate r hr = x.rotate s hs := by
  have hadd {a b : ℕ}
      (ha : ∀ i, (x.sheet ((finRotate x.size ^ a) i)).uncompleted = (x.sheet i).uncompleted)
      (hb : ∀ i, (x.sheet ((finRotate x.size ^ b) i)).uncompleted = (x.sheet i).uncompleted) (i) :
      (x.sheet ((finRotate x.size ^ (a + b)) i)).uncompleted = (x.sheet i).uncompleted := by
    rw [pow_add]
    exact (ha _).trans (hb i)
  have hq : ∀ m i, (x.sheet ((finRotate x.size ^ (m * s)) i)).uncompleted =
      (x.sheet i).uncompleted := fun m => by
    induction m with
    | zero => exact fun i => by rw [Nat.zero_mul, pow_zero, Equiv.Perm.one_apply]
    | succ m ih => exact Nat.succ_mul m s ▸ hadd ih hs
  have key : ∀ t ht, finRotate x.size ^ t = finRotate x.size ^ s →
      x.rotate t ht = (x.rotate _ (hq (x.size - 1))).symm := fun t ht hts => by
    have h1 : finRotate x.size ^ (t + (x.size - 1) * s) = 1 := by
      rw [pow_add, hts, ← pow_add, finRotate_pow_add_pred_mul]
    have h2 := (x.rotate_add t _ ht (hq _) (hadd ht (hq _))).symm.trans (x.rotate_eq_refl _ _ h1)
    ext v
    simpa using LinearEquiv.congr_fun h2 ((x.rotate _ (hq (x.size - 1))).symm v)
  exact (key r hr h).trans (key s hs rfl).symm

/-- The label of a line as a cyclic multimodule in the ribbon category of finite-dimensional vector
spaces, over the list of its algebras and signs: the same space with the same actions and
automorphisms. -/
def toCyclic (x : LineMultimodule k) :
    CyclicMultimodule (vectorSpaces k) algebra fun i => (x.sheet i).uncompleted where
  obj := FGModuleCat.of k x.carrier
  act i _ h := h ▸ place (M := FGModuleCat.of k x.carrier) (s := (x.sheet i).uncompleted) (x.act i)
    (x.act_one i) (x.act_mul i)
  act_comm i j hij := comm_actionEquiv (s := (x.sheet i).uncompleted)
    (t := (x.sheet j).uncompleted) |>.2 (x.act_comm i j hij.ne)
  rotation p _ h := (x.rotate p h).toFGModuleCatIso
  rotation_zero _ _ := by
    rw [x.rotate_eq_refl 0 _ (pow_zero _)]
    rfl
  rotation_add p q _ _ _ _ _ h := by
    rw [rotate_eq_of_pow_eq h (add_comm p q ▸ h) (by rw [add_comm]), x.rotate_add q p]
    rfl
  rotation_full _ _ := by
    rw [x.rotate_eq_refl _ _ (finRotate_pow_size _)]
    rfl
  rotation_act p _ h i := by
    rw [turnedAction_eq_id, Function.iterate_id]
    exact place_comp (h i) _ fun a b hab v => x.rotate_act p h i a b hab v

variable {n : ℕ} {sheet : Fin n → Sheet k}

/-- The label of a line of a cyclic multimodule over the algebras and signs of a list of labelled
surfaces whose regions match. -/
def ofCyclic (bulk : kˣ) (bulk_eq : ∀ i : Fin n, (i : ℕ) = 0 → bulk = (sheet i).before)
    (after_eq : ∀ i, (sheet i).after = (sheet (finRotate n i)).before)
    (M : CyclicMultimodule (vectorSpaces k) algebra fun i => (sheet i).uncompleted) :
    LineMultimodule k where
  size := n
  sheet := sheet
  bulk := bulk
  bulk_eq := bulk_eq
  after_eq := after_eq
  carrier := M.obj
  finite := M.obj.2
  act i := (actionEquiv (sheet i).uncompleted M.obj).symm (M.act i rfl).smul
  act_one i := (one_actionEquiv (s := (sheet i).uncompleted)).1 <| by
    rw [Equiv.apply_symm_apply]
    exact (M.act i rfl).one_smul
  act_mul i := (mul_actionEquiv (s := (sheet i).uncompleted)).1 <| by
    rw [Equiv.apply_symm_apply]
    exact (M.act i rfl).mul_smul
  act_comm := by
    have key : ∀ i j, i < j → ∀ a b,
        Commute ((actionEquiv (sheet i).uncompleted M.obj).symm (M.act i rfl).smul a)
          ((actionEquiv (sheet j).uncompleted M.obj).symm (M.act j rfl).smul b) := fun i j hij =>
      (comm_actionEquiv (s := (sheet i).uncompleted) (t := (sheet j).uncompleted)).1 <| by
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact M.act_comm i j hij
    exact fun i j hij a b => hij.lt_or_gt.elim (key i j · a b) fun h => (key j i h b a).symm
  rotate r hr := FGModuleCat.isoToLinearEquiv (rotateBy M r hr)
  rotate_eq_refl r hr h := by
    rw [rotateBy_eq_refl hr h]
    rfl
  rotate_add r s hr hs hrs := by
    have key : rotateBy M (r + s) hrs = rotateBy M s hs ≪≫ rotateBy M r hr := by
      rw [← rotateBy_add hs hr (add_comm r s ▸ hrs)]
      congr 1
      exact add_comm r s
    rw [key]
    rfl
  rotate_act r hr i a b hab v := by
    have hn : r % n ≤ n := (Nat.mod_lt _ i.pos).le
    have e : finRotate n ^ r = finRotate n ^ (r % n) := pow_eq_pow_mod r (finRotate_pow_size n)
    have h := M.rotation_act (r % n) hn (e ▸ hr) i
    rw [turnedAction_eq_id, Function.iterate_id, id_eq,
      CyclicMultimodule.smul_congr M.act (Equiv.congr_fun e.symm i) _ (hr i)] at h
    rw [rotateBy, dif_pos hn]
    exact symm_comp (hr i) h a b hab v

theorem rotateBy_toCyclic (x : LineMultimodule k) (r : ℕ) (h) :
    FGModuleCat.isoToLinearEquiv (rotateBy x.toCyclic r h) = x.rotate r h := by
  have e := (pow_eq_pow_mod r (finRotate_pow_size x.size)).symm
  have h' : ∀ i, (x.sheet ((finRotate x.size ^ (r % x.size)) i)).uncompleted =
      (x.sheet i).uncompleted := fun i => by rw [e, h]
  rw [← rotate_eq_of_pow_eq h' h e, rotateBy]
  split_ifs with hn
  · rfl
  · exact (x.rotate_eq_refl _ h' (Equiv.ext fun i => absurd (Nat.mod_lt r i.pos).le hn)).symm

theorem ofCyclic_toCyclic (x : LineMultimodule k) :
    ofCyclic x.bulk x.bulk_eq x.after_eq x.toCyclic = x := by
  have ha : (fun i => (actionEquiv (x.sheet i).uncompleted x.toCyclic.obj).symm
    (x.toCyclic.act i rfl).smul) = x.act := funext fun i => Equiv.symm_apply_apply _ _
  have hr : (fun r hr => FGModuleCat.isoToLinearEquiv (rotateBy x.toCyclic r hr)) = x.rotate :=
    funext fun r => funext fun h => rotateBy_toCyclic x r h
  obtain @⟨n, sheet, bulk, h₁, h₂, X, i₁, i₂, i₃, act, a₁, a₂, a₃, rot, r₁, r₂, r₃⟩ := x
  dsimp only at ha hr
  unfold ofCyclic
  congr

theorem toCyclic_ofCyclic (bulk : kˣ)
    (bulk_eq : ∀ i : Fin n, (i : ℕ) = 0 → bulk = (sheet i).before)
    (after_eq : ∀ i, (sheet i).after = (sheet (finRotate n i)).before)
    (M : CyclicMultimodule (vectorSpaces k) algebra fun i => (sheet i).uncompleted) :
    (ofCyclic bulk bulk_eq after_eq M).toCyclic = M := by
  refine CyclicMultimodule.ext' rfl (heq_of_eq ?_) (heq_of_eq ?_)
  · funext i a h
    subst h
    exact ModObj.ext _ _ (Equiv.apply_symm_apply _ _)
  · funext p hp h
    exact Eq.trans (Iso.ext rfl) (rotateBy_eq_rotation M hp h)

/-- **The labels of lines are the cyclic multimodules in vector spaces.**  Take a list of labelled
surfaces with signs whose regions match around the line.  Then every cyclic multimodule over
the list of their algebras and signs in the ribbon category of finite-dimensional vector spaces is
that of exactly one label.  So a label is a pair of a multimodule and a family of insertions. -/
theorem existsUnique_toCyclic (bulk : kˣ)
    (bulk_eq : ∀ i : Fin n, (i : ℕ) = 0 → bulk = (sheet i).before)
    (after_eq : ∀ i, (sheet i).after = (sheet (finRotate n i)).before)
    (M : CyclicMultimodule (vectorSpaces k) algebra fun i => (sheet i).uncompleted) :
    ∃! x : LineMultimodule k, x.bulk = bulk ∧
      (⟨x.size, x.sheet, x.toCyclic⟩ : Σ (n : ℕ) (sheet : Fin n → Sheet k),
        CyclicMultimodule (vectorSpaces k) algebra fun i => (sheet i).uncompleted) =
          ⟨n, sheet, M⟩ := by
  refine ⟨ofCyclic bulk bulk_eq after_eq M, ⟨rfl, ?_⟩, ?_⟩
  · exact congrArg (fun N => (⟨n, sheet, N⟩ : Σ (n : ℕ) (sheet : Fin n → Sheet k),
      CyclicMultimodule (vectorSpaces k) algebra fun i => (sheet i).uncompleted))
      (toCyclic_ofCyclic bulk bulk_eq after_eq M)
  · rintro x ⟨rfl, h⟩
    cases h
    exact (ofCyclic_toCyclic x).symm

end LineMultimodule

end DefectTQFT

end

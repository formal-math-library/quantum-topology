import Canon.CobordismGeneral.Algebras.Proofs.ChainModel
import Canon.CobordismGeneral.Algebras.Proofs.Small
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Gluing models of chains at a vertex

Two models of chains, of lengths `a` and `b`, with an identification of the algebra at the last
vertex of the first with that at the first vertex of the second, glue to a model on the vertices
of both: within one part nothing changes, and across the junction the carrier is the tensor
product over the junction algebra.

## Main definitions

* `CobordismGeneral.Algebras.BalancedTensor r l`: a balanced tensor product for any two actions.
* `CobordismGeneral.Algebras.Junction X Y`: an identification of the two algebras at the junction.
* `CobordismGeneral.Algebras.Junction.pullModel`: the glued model, read along any monotone map
  to the vertices of both parts.
* `CobordismGeneral.Algebras.Junction.tailEquiv`: from the junction on it is the second model.
-/

open scoped TensorProduct

noncomputable section

namespace CobordismGeneral.Algebras

section Tensor

variable {k : Type} [CommRing k] {M A N : Type} [AddCommGroup M] [Module k M] [AddCommGroup A]
  [Module k A] [AddCommGroup N] [Module k N]
  (r : M →ₗ[k] A →ₗ[k] M) (l : A →ₗ[k] N →ₗ[k] N)

/-- The relations of a tensor product balanced over two actions. -/
def balancedRel : Submodule k (M ⊗[k] N) :=
  Submodule.span k (Set.range fun p : M × A × N =>
    r p.1 p.2.1 ⊗ₜ[k] p.2.2 - p.1 ⊗ₜ[k] l p.2.1 p.2.2)

/-- The tensor product balanced over two actions. -/
abbrev BalancedTensor : Type := (M ⊗[k] N) ⧸ balancedRel r l

/-- The pure tensors of the balanced tensor product. -/
def balancedMk : M →ₗ[k] N →ₗ[k] BalancedTensor r l :=
  (TensorProduct.mk k M N).compr₂ (balancedRel r l).mkQ

/-- The balanced tensor product is universal. -/
theorem isBalanced_balancedMk : IsBalanced r l (balancedMk r l) where
  balanced m a n :=
    (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨(m, a, n), rfl⟩)
  existsUnique Z _ _ f hf := by
    have h : balancedRel r l ≤ (TensorProduct.lift f).ker := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨m, a, n⟩, rfl⟩
      simp [hf]
    refine ⟨(balancedRel r l).liftQ (TensorProduct.lift f) h,
      LinearMap.ext₂ fun m n => TensorProduct.lift.tmul m n, fun g hg => ?_⟩
    exact Submodule.linearMap_qext _ (TensorProduct.ext' fun m n =>
      (LinearMap.congr_fun₂ hg m n).trans (TensorProduct.lift.tmul m n).symm)

end Tensor

variable {k : Type} [Field k] {a b : ℕ}

/-- The vertices of two parts glued at a junction: those of the first, and those of the second
but its first. -/
abbrev Side (a b : ℕ) : Type := Fin (a + 1) ⊕ Fin b

/-- The order of the glued vertices: the first part comes first. -/
def SideLe : Side a b → Side a b → Prop
  | .inl i, .inl j => i ≤ j
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr i, .inr j => i ≤ j

/-- The order of the glued vertices is transitive. -/
theorem SideLe.trans : ∀ {s t v : Side a b}, SideLe s t → SideLe t v → SideLe s v
  | .inl _, .inl _, .inl _, h, h' => le_trans (α := Fin _) h h'
  | .inl _, _, .inr _, _, _ => trivial
  | .inl _, .inr _, .inl _, _, h' => h'.elim
  | .inr _, .inl _, _, h, _ => h.elim
  | .inr _, .inr _, .inl _, _, h' => h'.elim
  | .inr _, .inr _, .inr _, h, h' => le_trans (α := Fin _) h h'

/-- The order of the glued vertices is reflexive. -/
theorem SideLe.refl : ∀ s : Side a b, SideLe s s
  | .inl i => le_refl i
  | .inr i => le_refl i

variable (X : ChainModel k a) (Y : ChainModel k b)

/-- An identification of the algebra at the last vertex of `X` with that at the first vertex of
`Y`. -/
structure Junction where
  /-- The linear isomorphism of the algebras. -/
  equiv : X.V (Fin.last a) (Fin.last a) ≃ₗ[k] Y.V 0 0
  /-- It respects units. -/
  map_one : equiv (X.one (Fin.last a)) = Y.one 0
  /-- It respects products. -/
  map_comp : ∀ c d, equiv (X.comp le_rfl le_rfl c d) = Y.comp le_rfl le_rfl (equiv c) (equiv d)

namespace Junction

variable {X Y} (J : Junction X Y)

/-- The algebra at the junction acts on the carriers out of the first vertex of `Y`. -/
def act (j : Fin (b + 1)) : X.V (Fin.last a) (Fin.last a) →ₗ[k] Y.V 0 j →ₗ[k] Y.V 0 j :=
  Y.comp le_rfl (Fin.zero_le j) ∘ₗ J.equiv.toLinearMap

/-- The action at the junction is composition after the identification. -/
theorem act_apply (j : Fin (b + 1)) (c : X.V (Fin.last a) (Fin.last a)) (n : Y.V 0 j) :
    J.act j c n = Y.comp le_rfl (Fin.zero_le j) (J.equiv c) n :=
  rfl

/-- The carrier across the junction. -/
abbrev Cross (i : Fin (a + 1)) (j : Fin (b + 1)) : Type :=
  BalancedTensor (X.comp (Fin.le_last i) le_rfl) (J.act j)

/-- Composition across the junction. -/
abbrev cross (i : Fin (a + 1)) (j : Fin (b + 1)) :
    X.V i (Fin.last a) →ₗ[k] Y.V 0 j →ₗ[k] J.Cross i j :=
  balancedMk _ _

/-- The carrier across the junction is the balanced tensor product. -/
theorem isBalanced_cross (i : Fin (a + 1)) (j : Fin (b + 1)) :
    IsBalanced (X.comp (Fin.le_last i) le_rfl) (J.act j) (J.cross i j) :=
  isBalanced_balancedMk _ _

/-- Maps out of a carrier across the junction are determined on composites. -/
theorem cross_hom_ext {Z : Type} [AddCommGroup Z] [Module k Z] {i : Fin (a + 1)} {j : Fin (b + 1)}
    {f g : J.Cross i j →ₗ[k] Z} (h : ∀ m n, f (J.cross i j m n) = g (J.cross i j m n)) : f = g :=
  (J.isBalanced_cross i j).hom_ext h

/-- The composition of the first part with the carriers across the junction. -/
def leftAct {i i' : Fin (a + 1)} (h : i ≤ i') (j : Fin (b + 1)) :
    X.V i i' →ₗ[k] J.Cross i' j →ₗ[k] J.Cross i j where
  toFun x := (J.isBalanced_cross i' j).lift (J.cross i j ∘ₗ X.comp h (Fin.le_last i') x)
    fun m c n => by
      simp only [LinearMap.comp_apply]
      rw [← X.assoc, (J.isBalanced_cross i j).balanced]
  map_add' x y := J.cross_hom_ext fun m n => by simp
  map_smul' c x := J.cross_hom_ext fun m n => by simp

/-- The composition of the first part with a composite across the junction. -/
@[simp]
theorem leftAct_cross {i i' : Fin (a + 1)} (h : i ≤ i') (j : Fin (b + 1)) (x : X.V i i')
    (m : X.V i' (Fin.last a)) (n : Y.V 0 j) :
    J.leftAct h j x (J.cross i' j m n) = J.cross i j (X.comp h (Fin.le_last i') x m) n :=
  (J.isBalanced_cross i' j).lift_apply (J.cross i j ∘ₗ X.comp h (Fin.le_last i') x)
    (fun p c q => by
      simp only [LinearMap.comp_apply]
      rw [← X.assoc, (J.isBalanced_cross i j).balanced]) m n

/-- The composition of the carriers across the junction with the second part. -/
def rightAct (i : Fin (a + 1)) {j j' : Fin (b + 1)} (h : j ≤ j') :
    J.Cross i j →ₗ[k] Y.V j j' →ₗ[k] J.Cross i j' :=
  (J.isBalanced_cross i j).lift
    (LinearMap.mk₂ k (fun m n => J.cross i j' m ∘ₗ Y.comp (Fin.zero_le j) h n)
      (fun _ _ _ => LinearMap.ext fun _ => by simp) (fun _ _ _ => LinearMap.ext fun _ => by simp)
      (fun _ _ _ => LinearMap.ext fun _ => by simp) fun _ _ _ => LinearMap.ext fun _ => by simp)
    fun m c n => LinearMap.ext fun y => by
      simp only [LinearMap.mk₂_apply, LinearMap.comp_apply, act_apply]
      rw [Y.assoc, (J.isBalanced_cross i j').balanced, act_apply]

/-- The composition of a composite across the junction with the second part. -/
@[simp]
theorem rightAct_cross (i : Fin (a + 1)) {j j' : Fin (b + 1)} (h : j ≤ j')
    (m : X.V i (Fin.last a)) (n : Y.V 0 j) (y : Y.V j j') :
    J.rightAct i h (J.cross i j m n) y = J.cross i j' m (Y.comp (Fin.zero_le j) h n y) :=
  LinearMap.congr_fun (IsBalanced.lift_apply (J.isBalanced_cross i j) _ _ m n) y

/-- The compositions of the first part with a carrier across the junction compose. -/
theorem leftAct_leftAct {i i' i'' : Fin (a + 1)} (h : i ≤ i') (h' : i' ≤ i'') (j : Fin (b + 1))
    (x : X.V i i') (y : X.V i' i'') (z : J.Cross i'' j) :
    J.leftAct (h.trans h') j (X.comp h h' x y) z = J.leftAct h j x (J.leftAct h' j y z) := by
  induction z using (J.isBalanced_cross i'' j).induction_on with
  | zero => simp
  | tmul m n => rw [leftAct_cross, leftAct_cross, leftAct_cross, X.assoc]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The compositions of the two parts with a carrier across the junction commute. -/
theorem leftAct_rightAct {i i' : Fin (a + 1)} (h : i ≤ i') {j j' : Fin (b + 1)} (h' : j ≤ j')
    (x : X.V i i') (y : J.Cross i' j) (z : Y.V j j') :
    J.rightAct i h' (J.leftAct h j x y) z = J.leftAct h j' x (J.rightAct i' h' y z) := by
  induction y using (J.isBalanced_cross i' j).induction_on with
  | zero => simp
  | tmul m n => rw [leftAct_cross, rightAct_cross, rightAct_cross, leftAct_cross]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]

/-- The compositions of the second part with a carrier across the junction compose. -/
theorem rightAct_rightAct (i : Fin (a + 1)) {j j' j'' : Fin (b + 1)} (h : j ≤ j') (h' : j' ≤ j'')
    (x : J.Cross i j) (y : Y.V j j') (z : Y.V j' j'') :
    J.rightAct i h' (J.rightAct i h x y) z = J.rightAct i (h.trans h') x (Y.comp h h' y z) := by
  induction x using (J.isBalanced_cross i j).induction_on with
  | zero => simp
  | tmul m n => rw [rightAct_cross, rightAct_cross, rightAct_cross, Y.assoc]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]

/-- The carriers of the glued model. -/
def obj : Side a b → Side a b → ModuleCat.{0} k
  | .inl i, .inl j => ModuleCat.of k (X.V i j)
  | .inl i, .inr j => ModuleCat.of k (J.Cross i j.succ)
  | .inr _, .inl _ => ModuleCat.of k PUnit
  | .inr i, .inr j => ModuleCat.of k (Y.V i.succ j.succ)

/-- The units of the glued model. -/
def one : ∀ s : Side a b, J.obj s s
  | .inl i => X.one i
  | .inr i => Y.one i.succ

/-- The compositions of the glued model. -/
def comp : ∀ {s t v : Side a b}, SideLe s t → SideLe t v →
    (J.obj s t →ₗ[k] J.obj t v →ₗ[k] J.obj s v)
  | .inl _, .inl _, .inl _, h, h' => X.comp h h'
  | .inl _, .inl _, .inr l, h, _ => J.leftAct h l.succ
  | .inl i, .inr _, .inr _, _, h' => J.rightAct i (Fin.succ_le_succ_iff.2 h')
  | .inl _, .inr _, .inl _, _, h' => h'.elim
  | .inr _, .inl _, _, h, _ => h.elim
  | .inr _, .inr _, .inl _, _, h' => h'.elim
  | .inr _, .inr _, .inr _, h, h' =>
    Y.comp (Fin.succ_le_succ_iff.2 h) (Fin.succ_le_succ_iff.2 h')

/-- The units of the glued model are neutral on the left. -/
theorem one_comp : ∀ {s t : Side a b} (h : SideLe s t) (x : J.obj s t),
    J.comp (SideLe.refl s) h (J.one s) x = x
  | .inl i, .inl _, h, x => X.one_comp h x
  | .inl i, .inr l, _, x => by
    refine LinearMap.congr_fun (J.cross_hom_ext (f := J.leftAct (le_refl i) l.succ (X.one i))
      (g := LinearMap.id) fun m n => ?_) x
    rw [leftAct_cross, X.one_comp, LinearMap.id_apply]
  | .inr _, .inl _, h, _ => h.elim
  | .inr _, .inr _, h, x => Y.one_comp (Fin.succ_le_succ_iff.2 h) x

/-- The units of the glued model are neutral on the right. -/
theorem comp_one : ∀ {s t : Side a b} (h : SideLe s t) (x : J.obj s t),
    J.comp h (SideLe.refl t) x (J.one t) = x
  | .inl _, .inl _, h, x => X.comp_one h x
  | .inl i, .inr l, _, x => by
    refine LinearMap.congr_fun (J.cross_hom_ext
      (f := (J.rightAct i (le_refl l.succ)).flip (Y.one l.succ))
      (g := LinearMap.id) fun m n => ?_) x
    rw [LinearMap.flip_apply, rightAct_cross, Y.comp_one, LinearMap.id_apply]
  | .inr _, .inl _, h, _ => h.elim
  | .inr _, .inr _, h, x => Y.comp_one (Fin.succ_le_succ_iff.2 h) x

/-- Composition in the glued model is associative. -/
theorem assoc : ∀ {s t v w : Side a b} (h₁ : SideLe s t) (h₂ : SideLe t v) (h₃ : SideLe v w)
    (x : J.obj s t) (y : J.obj t v) (z : J.obj v w),
    J.comp (h₁.trans h₂) h₃ (J.comp h₁ h₂ x y) z = J.comp h₁ (h₂.trans h₃) x (J.comp h₂ h₃ y z)
  | .inl _, .inl _, .inl _, .inl _, h₁, h₂, h₃, x, y, z => X.assoc h₁ h₂ h₃ x y z
  | .inl _, .inl _, .inl _, .inr w, h₁, h₂, _, x, y, z => J.leftAct_leftAct h₁ h₂ w.succ x y z
  | .inl _, .inl _, .inr _, .inr _, h₁, _, h₃, x, y, z =>
    J.leftAct_rightAct h₁ (Fin.succ_le_succ_iff.2 h₃) x y z
  | .inl i, .inr _, .inr _, .inr _, _, h₂, h₃, x, y, z =>
    J.rightAct_rightAct i (Fin.succ_le_succ_iff.2 h₂) (Fin.succ_le_succ_iff.2 h₃) x y z
  | .inr _, .inr _, .inr _, .inr _, h₁, h₂, h₃, x, y, z =>
    Y.assoc (Fin.succ_le_succ_iff.2 h₁) (Fin.succ_le_succ_iff.2 h₂) (Fin.succ_le_succ_iff.2 h₃)
      x y z
  | .inr _, .inl _, _, _, h₁, _, _, _, _, _ => h₁.elim
  | _, .inr _, .inl _, _, _, h₂, _, _, _, _ => h₂.elim
  | _, _, .inr _, .inl _, _, _, h₃, _, _, _ => h₃.elim

/-- The compositions of the glued model are balanced tensor products. -/
theorem balanced : ∀ {s t v : Side a b} (h₁ : SideLe s t) (h₂ : SideLe t v),
    IsBalanced (k := k) (M := J.obj s t) (A := J.obj t t) (N := J.obj t v) (L := J.obj s v)
      (J.comp h₁ (SideLe.refl t)) (J.comp (SideLe.refl t) h₂) (J.comp h₁ h₂)
  | .inl _, .inl _, .inl _, h₁, h₂ => X.balanced h₁ h₂
  | .inl i, .inl j, .inr v, h₁, _ =>
    IsBalanced.assocLeft (X.balanced h₁ (Fin.le_last j)) (J.isBalanced_cross j v.succ)
      (J.isBalanced_cross i v.succ) (fun p q c => (X.assoc h₁ _ le_rfl p q c).symm)
      (fun c q d => (J.leftAct_cross (le_refl j) v.succ c q d).symm)
      fun p q d => (J.leftAct_cross h₁ v.succ p q d).symm
  | .inl i, .inr j, .inr v, _, h₂ =>
    IsBalanced.assocRight (J.isBalanced_cross i j.succ)
      (Y.balanced (Fin.zero_le j.succ) (Fin.succ_le_succ_iff.2 h₂)) (J.isBalanced_cross i v.succ)
      (fun p q c => (J.rightAct_cross i (le_refl j.succ) p q c).symm)
      (fun c q d => Y.assoc le_rfl _ _ (J.equiv c) q d)
      fun p q d => J.rightAct_cross i (Fin.succ_le_succ_iff.2 h₂) p q d
  | .inl _, .inr _, .inl _, _, h₂ => h₂.elim
  | .inr _, .inl _, _, h₁, _ => h₁.elim
  | .inr _, .inr _, .inl _, _, h₂ => h₂.elim
  | .inr _, .inr _, .inr _, h₁, h₂ =>
    Y.balanced (Fin.succ_le_succ_iff.2 h₁) (Fin.succ_le_succ_iff.2 h₂)

/-- The glued model read along a monotone map to the glued vertices. -/
def pullModel {q : ℕ} (σ : Fin (q + 1) → Side a b) (hσ : ∀ i j, i ≤ j → SideLe (σ i) (σ j)) :
    ChainModel k q where
  V i j := J.obj (σ i) (σ j)
  one i := J.one (σ i)
  comp hij hjl := J.comp (hσ _ _ hij) (hσ _ _ hjl)
  one_comp hij x := J.one_comp (hσ _ _ hij) x
  comp_one hij x := J.comp_one (hσ _ _ hij) x
  assoc hij hjl hlm x y z := J.assoc (hσ _ _ hij) (hσ _ _ hjl) (hσ _ _ hlm) x y z
  balanced hij hjl := J.balanced (hσ _ _ hij) (hσ _ _ hjl)

/-- The vertices of the second part among the glued ones. -/
def tailSide : Fin (b + 1) → Side a b :=
  Fin.cases (.inl (Fin.last a)) .inr

/-- The vertices of the second part are in the order of the part. -/
theorem sideLe_tailSide : ∀ {i j : Fin (b + 1)}, i ≤ j →
    SideLe (tailSide (a := a) i) (tailSide j) := by
  intro i j h
  induction i using Fin.cases with
  | zero => induction j using Fin.cases with
    | zero => exact le_refl (Fin.last a)
    | succ j => trivial
  | succ i => induction j using Fin.cases with
    | zero => exact absurd h (not_le.2 (Fin.succ_pos i))
    | succ j => exact Fin.succ_le_succ_iff.1 h

/-- The tensor product of the junction algebra with a carrier out of the junction is that
carrier. -/
theorem isBalanced_act (j : Fin (b + 1)) :
    IsBalanced (X.comp (Fin.le_last (Fin.last a)) le_rfl) (J.act j) (J.act j) :=
  isBalanced_of_left_unit _ _ (X.one (Fin.last a)) (X.one_comp le_rfl)
    (fun n => by rw [act_apply, J.map_one, Y.one_comp])
    fun c d n => by rw [act_apply, act_apply, act_apply, J.map_comp, Y.assoc]

/-- From the junction on the glued model is the second model. -/
def tailEquiv : ∀ i j : Fin (b + 1), i ≤ j → (J.obj (tailSide i) (tailSide j) ≃ₗ[k] Y.V i j) := by
  intro i
  refine Fin.cases (fun j => ?_) (fun i j => ?_) i
  · exact Fin.cases (fun _ => J.equiv)
      (fun j _ => (J.isBalanced_cross (Fin.last a) j.succ).equiv (J.isBalanced_act j.succ)) j
  · exact Fin.cases (fun h => absurd h (not_le.2 (Fin.succ_pos i)))
      (fun j _ => LinearEquiv.refl k (Y.V i.succ j.succ)) j

/-- The identification of the carriers out of the junction turns the compositions of the first
part into compositions after the identification. -/
theorem equiv_leftAct (l : Fin (b + 1)) (x : X.V (Fin.last a) (Fin.last a))
    (y : J.Cross (Fin.last a) l) :
    (J.isBalanced_cross _ l).equiv (J.isBalanced_act l) (J.leftAct (le_refl (Fin.last a)) l x y) =
      Y.comp le_rfl (Fin.zero_le l) (J.equiv x)
        ((J.isBalanced_cross _ l).equiv (J.isBalanced_act l) y) := by
  induction y using (J.isBalanced_cross (Fin.last a) l).induction_on with
  | zero => simp
  | tmul m n =>
    rw [leftAct_cross, IsBalanced.equiv_apply, IsBalanced.equiv_apply, act_apply, act_apply,
      J.map_comp, Y.assoc]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The identification of the carriers out of the junction commutes with the compositions of the
second part. -/
theorem equiv_rightAct {j l : Fin (b + 1)} (h : j ≤ l) (x : J.Cross (Fin.last a) j)
    (y : Y.V j l) :
    (J.isBalanced_cross _ l).equiv (J.isBalanced_act l) (J.rightAct (Fin.last a) h x y) =
      Y.comp (Fin.zero_le j) h ((J.isBalanced_cross _ j).equiv (J.isBalanced_act j) x) y := by
  induction x using (J.isBalanced_cross (Fin.last a) j).induction_on with
  | zero => simp
  | tmul m n =>
    rw [rightAct_cross, IsBalanced.equiv_apply, IsBalanced.equiv_apply, act_apply, act_apply,
      Y.assoc]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]

/-- From the junction on the units of the glued model are those of the second model. -/
theorem tailEquiv_one (i : Fin (b + 1)) :
    J.tailEquiv i i le_rfl (J.one (tailSide i)) = Y.one i := by
  induction i using Fin.cases with
  | zero => exact J.map_one
  | succ i => rfl

/-- From the junction on composition in the glued model is that of the second model. -/
theorem tailEquiv_comp {i j l : Fin (b + 1)} (hij : i ≤ j) (hjl : j ≤ l)
    (x : J.obj (tailSide i) (tailSide j)) (y : J.obj (tailSide j) (tailSide l)) :
    J.tailEquiv i l (hij.trans hjl) (J.comp (sideLe_tailSide hij) (sideLe_tailSide hjl) x y) =
      Y.comp hij hjl (J.tailEquiv i j hij x) (J.tailEquiv j l hjl y) := by
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero =>
      induction l using Fin.cases with
      | zero => exact J.map_comp x y
      | succ l => exact J.equiv_leftAct l.succ x y
    | succ j =>
      induction l using Fin.cases with
      | zero => exact absurd hjl (not_le.2 (Fin.succ_pos j))
      | succ l => exact J.equiv_rightAct hjl x y
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd hij (not_le.2 (Fin.succ_pos i))
    | succ j =>
      induction l using Fin.cases with
      | zero => exact absurd hjl (not_le.2 (Fin.succ_pos j))
      | succ l => rfl

/-- The carriers of the glued model have countable dimension if those of the parts have. -/
theorem rank_obj_le (hX : ∀ i j, i ≤ j → Module.rank k (X.V i j) ≤ Cardinal.aleph0)
    (hY : ∀ i j, i ≤ j → Module.rank k (Y.V i j) ≤ Cardinal.aleph0) :
    ∀ {s t : Side a b}, SideLe s t → Module.rank k (J.obj s t) ≤ Cardinal.aleph0
  | .inl _, .inl _, h => hX _ _ h
  | .inl i, .inr j, _ => (J.isBalanced_cross i j.succ).rank_le_aleph0 (hX _ _ (Fin.le_last i))
      (hY _ _ (Fin.zero_le j.succ))
  | .inr _, .inl _, h => h.elim
  | .inr _, .inr _, h => hY _ _ (Fin.succ_le_succ_iff.2 h)

end Junction

end CobordismGeneral.Algebras

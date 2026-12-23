/-
Corepresentations of two quantum groups linked by an equivalence of intertwiner spaces.
-/
import Canon.Lemmas.Checks.MonoidalEquivalence.Casts
import Canon.Lemmas.Checks.MonoidalEquivalence.Decomposition

/-!
# Linked corepresentations

Let `φ` be a monoidal equivalence of `G` and `H` by intertwiner spaces.  A corepresentation `V` of
`G` and a corepresentation `V'` of `H` are linked when intertwiners `sₐ : wₐ → V` and
`s'ₐ : φ(wₐ) → V'` out of finitely many words are given with `∑ sₐ sₐ* = 1`, `∑ s'ₐ s'ₐ* = 1` and
`φ(s_b* sₐ) = s'_b* s'ₐ`.  Two morphisms `f` and `g` between linked corepresentations are related
when `φ(t_b* f sₐ) = t'_b* g s'ₐ`.

## Main results

* `Checks.MonoidalEquivalence.Link.exists_rel`, `Checks.MonoidalEquivalence.Link.Rel.unique`: each
  morphism has exactly one related morphism, in both directions.
* `Checks.MonoidalEquivalence.exists_link`, `Checks.MonoidalEquivalence.exists_link_left`: every
  corepresentation has a linked one, in both directions.
-/

open CategoryTheory MonoidalCategory UnitaryCorep TensorCat.DaggerCategory

noncomputable section

universe u v w

namespace Checks.MonoidalEquivalence

variable {n m : ℕ} {G : CompactMatrixQuantumGroup.{u} n} {H : CompactMatrixQuantumGroup.{u} m}
  {I : Type v} {J : Type w} {X : I → UnitaryCorep G} {Y : J → UnitaryCorep H} {ε : I} {ε' : J}

/-- A link of two corepresentations: matching frames of intertwiners out of words. -/
structure Link (φ : IntertwinerEquiv X Y ε ε') (V : UnitaryCorep G) (V' : UnitaryCorep H) where
  /-- The index type of the frames. -/
  index : Type
  [fintype : Fintype index]
  /-- The words. -/
  wd : index → FreeSemigroup I
  /-- The intertwiners to `V`. -/
  left : ∀ a, word X (wd a) ⟶ V
  /-- The intertwiners to `V'`. -/
  right : ∀ a, word (fun x => Y (φ.toEquiv x)) (wd a) ⟶ V'
  /-- The ranges of the intertwiners to `V` span. -/
  sum_left : ∑ a, dagger (left a) ≫ left a = 𝟙 V
  /-- The ranges of the intertwiners to `V'` span. -/
  sum_right : ∑ a, dagger (right a) ≫ right a = 𝟙 V'
  /-- The frames match. -/
  pair : ∀ a b, φ.map _ _ (left a ≫ dagger (left b)) = right a ≫ dagger (right b)

namespace Link

variable {φ : IntertwinerEquiv X Y ε ε'} {U V W : UnitaryCorep G} {U' V' W' : UnitaryCorep H}

instance (P : Link φ V V') : Fintype P.index := P.fintype

/-- Two morphisms between linked corepresentations are related when they correspond in the
frames. -/
def Rel (P : Link φ V V') (Q : Link φ W W') (f : V ⟶ W) (g : V' ⟶ W') : Prop :=
  ∀ a b, φ.map _ _ (P.left a ≫ f ≫ dagger (Q.left b)) = P.right a ≫ g ≫ dagger (Q.right b)

/-- A morphism is the sum of its components. -/
theorem eq_sum {C : Type*} [Category C] [Preadditive C] {V W : C} {o p : Type*} [Fintype o]
    [Fintype p] {A : o → C} {B : p → C} {s : ∀ a, A a ⟶ V} {s' : ∀ a, V ⟶ A a} {t : ∀ b, B b ⟶ W}
    {t' : ∀ b, W ⟶ B b} (hs : ∑ a, s' a ≫ s a = 𝟙 V) (ht : ∑ b, t' b ≫ t b = 𝟙 W) (f : V ⟶ W) :
    f = ∑ a, ∑ b, s' a ≫ (s a ≫ f ≫ t' b) ≫ t b := by
  calc f = (∑ a, s' a ≫ s a) ≫ f ≫ ∑ b, t' b ≫ t b := by
        rw [hs, ht, Category.id_comp, Category.comp_id]
    _ = _ := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
        exact Finset.sum_comm

/-- A morphism has at most one related morphism. -/
theorem Rel.unique {P : Link φ V V'} {Q : Link φ W W'} {f : V ⟶ W} {g g' : V' ⟶ W'}
    (h : P.Rel Q f g) (h' : P.Rel Q f g') : g = g' := by
  rw [eq_sum P.sum_right Q.sum_right g, eq_sum P.sum_right Q.sum_right g']
  simp only [← h _ _, ← h' _ _]

/-- At most one morphism is related to a given one. -/
theorem Rel.unique_left {P : Link φ V V'} {Q : Link φ W W'} {f f' : V ⟶ W} {g : V' ⟶ W'}
    (h : P.Rel Q f g) (h' : P.Rel Q f' g) : f = f' := by
  rw [eq_sum P.sum_left Q.sum_left f, eq_sum P.sum_left Q.sum_left f']
  simp only [(φ.map _ _).injective ((h _ _).trans (h' _ _).symm)]

/-- Every morphism has a related one. -/
theorem exists_rel (P : Link φ V V') (Q : Link φ W W') (f : V ⟶ W) : ∃ g, P.Rel Q f g := by
  refine ⟨∑ a, ∑ b, dagger (P.right a) ≫ φ.map _ _ (P.left a ≫ f ≫ dagger (Q.left b)) ≫ Q.right b,
    fun c d => ?_⟩
  have key : ∀ a b, P.right c ≫ (dagger (P.right a) ≫
      φ.map _ _ (P.left a ≫ f ≫ dagger (Q.left b)) ≫ Q.right b) ≫ dagger (Q.right d) =
      φ.map _ _ (P.left c ≫ (dagger (P.left a) ≫ (P.left a ≫ f ≫ dagger (Q.left b)) ≫
        Q.left b) ≫ dagger (Q.left d)) := by
    intro a b
    simp only [Category.assoc]
    rw [← Q.pair, ← Category.assoc (P.right c), ← P.pair, ← φ.map_comp, ← φ.map_comp]
    simp only [Category.assoc]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, key, ← map_sum]
  conv_lhs => rw [eq_sum P.sum_left Q.sum_left f]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum]

/-- Every morphism between the linked corepresentations is related to one between the given
ones. -/
theorem exists_rel_left (P : Link φ V V') (Q : Link φ W W') (g : V' ⟶ W') : ∃ f, P.Rel Q f g := by
  refine ⟨∑ a, ∑ b, dagger (P.left a) ≫
    (φ.map _ _).symm (P.right a ≫ g ≫ dagger (Q.right b)) ≫ Q.left b, fun c d => ?_⟩
  have key : ∀ a b, φ.map _ _ (P.left c ≫ (dagger (P.left a) ≫
      (φ.map _ _).symm (P.right a ≫ g ≫ dagger (Q.right b)) ≫ Q.left b) ≫ dagger (Q.left d)) =
      P.right c ≫ (dagger (P.right a) ≫ (P.right a ≫ g ≫ dagger (Q.right b)) ≫
        Q.right b) ≫ dagger (Q.right d) := by
    intro a b
    have e : P.left c ≫ (dagger (P.left a) ≫
      (φ.map _ _).symm (P.right a ≫ g ≫ dagger (Q.right b)) ≫ Q.left b) ≫ dagger (Q.left d) =
      (P.left c ≫ dagger (P.left a)) ≫ (φ.map _ _).symm (P.right a ≫ g ≫ dagger (Q.right b)) ≫
        Q.left b ≫ dagger (Q.left d) := by
      simp only [Category.assoc]
    rw [e, φ.map_comp, φ.map_comp, P.pair, Q.pair, LinearEquiv.apply_symm_apply]
    simp only [Category.assoc]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, map_sum, key]
  conv_rhs => rw [eq_sum P.sum_right Q.sum_right g]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum]

/-- The identities are related. -/
theorem Rel.id (P : Link φ V V') : P.Rel P (𝟙 V) (𝟙 V') := fun a b => by
  rw [Category.id_comp, Category.id_comp, P.pair]

/-- Relatedness respects composition. -/
theorem Rel.comp {P : Link φ U U'} {Q : Link φ V V'} {R : Link φ W W'} {f : U ⟶ V} {f' : V ⟶ W}
    {g : U' ⟶ V'} {g' : V' ⟶ W'} (h : P.Rel Q f g) (h' : Q.Rel R f' g') :
    P.Rel R (f ≫ f') (g ≫ g') := by
  intro a b
  calc φ.map _ _ (P.left a ≫ (f ≫ f') ≫ dagger (R.left b))
      = φ.map _ _ (P.left a ≫ f ≫ (∑ c, dagger (Q.left c) ≫ Q.left c) ≫ f' ≫
          dagger (R.left b)) := by rw [Q.sum_left, Category.id_comp, Category.assoc]
    _ = ∑ c, φ.map _ _ (P.left a ≫ f ≫ dagger (Q.left c)) ≫
          φ.map _ _ (Q.left c ≫ f' ≫ dagger (R.left b)) := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, map_sum, ← φ.map_comp,
          Category.assoc]
    _ = P.right a ≫ g ≫ (∑ c, dagger (Q.right c) ≫ Q.right c) ≫ g' ≫ dagger (R.right b) := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, h _ _, h' _ _, Category.assoc]
    _ = _ := by rw [Q.sum_right, Category.id_comp, Category.assoc]

/-- Relatedness respects the dagger. -/
theorem Rel.dagger {P : Link φ V V'} {Q : Link φ W W'} {f : V ⟶ W} {g : V' ⟶ W'}
    (h : P.Rel Q f g) :
    Q.Rel P (TensorCat.DaggerCategory.dagger f) (TensorCat.DaggerCategory.dagger g) := by
  intro a b
  have e := congrArg TensorCat.DaggerCategory.dagger (h b a)
  rw [← φ.map_dagger] at e
  simpa only [dagger_comp, dagger_dagger, Category.assoc] using e

/-- Relatedness is additive. -/
theorem Rel.add {P : Link φ V V'} {Q : Link φ W W'} {f f' : V ⟶ W} {g g' : V' ⟶ W'}
    (h : P.Rel Q f g) (h' : P.Rel Q f' g') : P.Rel Q (f + f') (g + g') := fun a b => by
  simp only [Preadditive.add_comp, Preadditive.comp_add, map_add, h _ _, h' _ _]

/-- Relatedness is homogeneous. -/
theorem Rel.smul (z : ℂ) {P : Link φ V V'} {Q : Link φ W W'} {f : V ⟶ W} {g : V' ⟶ W'}
    (h : P.Rel Q f g) : P.Rel Q (z • f) (z • g) := fun a b => by
  simp only [Linear.smul_comp, Linear.comp_smul, map_smul, h _ _]

/-- Frames of joined words match when the frames of the words do. -/
theorem frame_comp {K : CompactMatrixQuantumGroup.{u} n} {Z : I → UnitaryCorep K}
    {v w v' w' : FreeSemigroup I} {V V₁ W W₁ : UnitaryCorep K} (s : word Z v ⟶ V) (t : word Z w ⟶ W)
    (s' : word Z v' ⟶ V₁) (t' : word Z w' ⟶ W₁) (f : V ⟶ V₁) (g : W ⟶ W₁) :
    ((join Z v w).inv ≫ (s ⊗ₘ t)) ≫ (f ⊗ₘ g) ≫ TensorCat.DaggerCategory.dagger
      ((join Z v' w').inv ≫ (s' ⊗ₘ t')) =
      tensorWord (s ≫ f ≫ TensorCat.DaggerCategory.dagger s')
        (t ≫ g ≫ TensorCat.DaggerCategory.dagger t') := by
  rw [dagger_comp, dagger_tensorHom, inv_eq_dagger (isCastHom_join v' w'), dagger_dagger,
    tensorWord]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]

/-- The frames of joined words span. -/
theorem sum_frame {K : CompactMatrixQuantumGroup.{u} n} {Z : I → UnitaryCorep K} {o p : Type*}
    [Fintype o] [Fintype p] {v : o → FreeSemigroup I} {w : p → FreeSemigroup I}
    {V W : UnitaryCorep K} {s : ∀ a, word Z (v a) ⟶ V} {t : ∀ b, word Z (w b) ⟶ W}
    (hs : ∑ a, TensorCat.DaggerCategory.dagger (s a) ≫ s a = 𝟙 V)
    (ht : ∑ b, TensorCat.DaggerCategory.dagger (t b) ≫ t b = 𝟙 W) :
    ∑ a : o × p, TensorCat.DaggerCategory.dagger ((join Z (v a.1) (w a.2)).inv ≫ (s a.1 ⊗ₘ t a.2)) ≫
      (join Z (v a.1) (w a.2)).inv ≫ (s a.1 ⊗ₘ t a.2) = 𝟙 (V ⊗ W) := by
  rw [← id_tensorHom_id, ← hs, ← ht, sum_tensor, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tensor_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [dagger_comp, dagger_tensorHom, inv_eq_dagger (isCastHom_join _ _), dagger_dagger,
    Category.assoc, ← inv_eq_dagger (isCastHom_join _ _), Iso.hom_inv_id_assoc,
    tensorHom_comp_tensorHom]

/-- The tensor product of two links. -/
def tensor (P : Link φ V V') (Q : Link φ W W') : Link φ (V ⊗ W) (V' ⊗ W') where
  index := P.index × Q.index
  wd a := P.wd a.1 * Q.wd a.2
  left a := (join _ _ _).inv ≫ (P.left a.1 ⊗ₘ Q.left a.2)
  right a := (join _ _ _).inv ≫ (P.right a.1 ⊗ₘ Q.right a.2)
  sum_left := sum_frame P.sum_left Q.sum_left
  sum_right := sum_frame P.sum_right Q.sum_right
  pair a b := by
    have h₁ := frame_comp (P.left a.1) (Q.left a.2) (P.left b.1) (Q.left b.2) (𝟙 _) (𝟙 _)
    have h₂ := frame_comp (P.right a.1) (Q.right a.2) (P.right b.1) (Q.right b.2) (𝟙 _) (𝟙 _)
    rw [id_tensorHom_id, Category.id_comp, Category.id_comp, Category.id_comp] at h₁ h₂
    rw [h₁, h₂, φ.map_tensor, P.pair, Q.pair]

/-- Relatedness respects tensor products. -/
theorem Rel.tensor {V₁ W₁ : UnitaryCorep G} {V₁' W₁' : UnitaryCorep H} {P : Link φ V V'}
    {P₁ : Link φ V₁ V₁'} {Q : Link φ W W'} {Q₁ : Link φ W₁ W₁'} {f : V ⟶ V₁} {f' : V' ⟶ V₁'}
    {g : W ⟶ W₁} {g' : W' ⟶ W₁'} (hf : P.Rel P₁ f f') (hg : Q.Rel Q₁ g g') :
    (P.tensor Q).Rel (P₁.tensor Q₁) (f ⊗ₘ g) (f' ⊗ₘ g') := fun a b => by
  refine (congrArg (φ.map _ _) (frame_comp _ _ _ _ f g)).trans ?_
  rw [φ.map_tensor, hf, hg]
  exact (frame_comp _ _ _ _ f' g').symm

/-- Morphisms which carry the frames of one link to those of the other, up to corresponding
intertwiners of words, are related. -/
theorem Rel.of_index {P : Link φ V V'} {Q : Link φ W W'} {f : V ⟶ W} {g : V' ⟶ W'}
    (e : P.index → Q.index) (h : ∀ a, ∃ c : word X (P.wd a) ⟶ word X (Q.wd (e a)),
      P.left a ≫ f = c ≫ Q.left (e a) ∧ P.right a ≫ g = φ.map _ _ c ≫ Q.right (e a)) :
    P.Rel Q f g := fun a b => by
  obtain ⟨c, h₁, h₂⟩ := h a
  rw [← Category.assoc, h₁, Category.assoc, φ.map_comp, Q.pair, ← Category.assoc, ← h₂,
    Category.assoc]

end Link

end Checks.MonoidalEquivalence

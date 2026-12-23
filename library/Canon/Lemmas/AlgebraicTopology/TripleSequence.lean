/-
The exact sequence of a triple of spaces, from the exact sequences of pairs.
-/
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Exact.Basic
import Mathlib.Topology.Category.TopPair

/-!
# The exact sequence of a triple from the exact sequences of pairs

Let `Aⁿ` be contravariant functors from pairs of spaces to abelian groups, one for every
integer `n`, with natural connecting homomorphisms `dⁿ : Aⁿ(Y) ⟶ Aⁿ⁺¹(X, Y)` for which the
sequence `⋯ ⟶ Aⁿ(X, Y) ⟶ Aⁿ(X) ⟶ Aⁿ(Y) ⟶ Aⁿ⁺¹(X, Y) ⟶ ⋯` of every pair is exact.  For a
triple `Z ⊆ Y ⊆ X`, given by embeddings `i : Z ⟶ Y` and `k : Y ⟶ X`, the composite
`Aⁿ(Y, Z) ⟶ Aⁿ(Y) ⟶ Aⁿ⁺¹(X, Y)` of the restriction and of `dⁿ` is a connecting homomorphism
for which the sequence `⋯ ⟶ Aⁿ(X, Y) ⟶ Aⁿ(X, Z) ⟶ Aⁿ(Y, Z) ⟶ Aⁿ⁺¹(X, Y) ⟶ ⋯` is exact
(Eilenberg and Steenrod, Foundations of algebraic topology, Theorem I.10.2).

## Main statements

* `TopPair.TripleSequence.δ A d n i k hi hk`: the connecting homomorphism of the triple.
* `TopPair.TripleSequence.δ_naturality`: it is natural in the triple.
* `TopPair.TripleSequence.subsingleton_obj_diag`: the groups of a pair `(Y, Y)` are trivial.
* `TopPair.TripleSequence.exact₁`, `exact₂`, `exact₃`: the sequence of the triple is exact.
-/

universe u

open CategoryTheory Opposite Topology

namespace TopPair.TripleSequence

variable (A : ℤ → TopPair.{u}ᵒᵖ ⥤ AddCommGrpCat.{u})

/-- Restricting along `g` and then along `f` is restricting along `f ≫ g`. -/
theorem map_map_apply (n : ℤ) {P Q R : TopPair.{u}} (f : P ⟶ Q) (g : Q ⟶ R)
    (x : (A n).obj (op R)) :
    ((A n).map f.op).hom (((A n).map g.op).hom x) = ((A n).map (f ≫ g).op).hom x := by
  rw [op_comp, Functor.map_comp]
  rfl

variable (d : ∀ n : ℤ, proj₂.op ⋙ incl.op ⋙ A n ⟶ A (n + 1))

/-- The connecting homomorphisms commute with the maps that a map of pairs induces. -/
theorem d_map_apply (n : ℤ) {P Q : TopPair.{u}} (f : P ⟶ Q)
    (y : (A n).obj (op (incl.obj Q.snd))) :
    ((d n).app (op P)).hom (((A n).map (incl.map (proj₂.map f)).op).hom y) =
      ((A (n + 1)).map f.op).hom (((d n).app (op Q)).hom y) :=
  ConcreteCategory.congr_hom ((d n).naturality f.op) y

variable {Z Y X : TopCat.{u}} (i : Z ⟶ Y) (k : Y ⟶ X) (hi : IsEmbedding i) (hk : IsEmbedding k)

/-- The connecting homomorphism `Aⁿ(Y, Z) ⟶ Aⁿ⁺¹(X, Y)` of a triple: the restriction
`Aⁿ(Y, Z) ⟶ Aⁿ(Y)` followed by the connecting homomorphism of the pair `(X, Y)`. -/
def δ (n : ℤ) : (A n).obj (op (TopPair.of i hi)) ⟶ (A (n + 1)).obj (op (TopPair.of k hk)) :=
  (A n).map (j (TopPair.of i hi)).op ≫ (d n).app (op (TopPair.of k hk))

theorem δ_apply (n : ℤ) (y : (A n).obj (op (TopPair.of i hi))) :
    (δ A d i k hi hk n).hom y =
      ((d n).app (op (TopPair.of k hk))).hom (((A n).map (j (TopPair.of i hi)).op).hom y) :=
  rfl

/-- The connecting homomorphism of a triple is natural in the triple. -/
theorem δ_naturality (n : ℤ) {Z' Y' X' : TopCat.{u}} {i' : Z' ⟶ Y'} {k' : Y' ⟶ X'}
    (hi' : IsEmbedding i') (hk' : IsEmbedding k') (fZ : Z ⟶ Z') (fY : Y ⟶ Y') (fX : X ⟶ X')
    (wi : fZ ≫ i' = i ≫ fY) (wk : fY ≫ k' = k ≫ fX) :
    (A n).map (TopPair.ofHom (X := TopPair.of i hi) (Y := TopPair.of i' hi') fY fZ wi).op ≫
        δ A d i k hi hk n =
      δ A d i' k' hi' hk' n ≫
        (A (n + 1)).map
          (TopPair.ofHom (X := TopPair.of k hk) (Y := TopPair.of k' hk') fX fY wk).op := by
  have h1 : j (TopPair.of i hi) ≫
      TopPair.ofHom (X := TopPair.of i hi) (Y := TopPair.of i' hi') fY fZ wi =
        incl.map fY ≫ j (TopPair.of i' hi') := by
    ext x <;> first | rfl | cases x
  have h2 := (d n).naturality
    (TopPair.ofHom (X := TopPair.of k hk) (Y := TopPair.of k' hk') fX fY wk).op
  have e1 : (A n).map
      (TopPair.ofHom (X := TopPair.of i hi) (Y := TopPair.of i' hi') fY fZ wi).op ≫
        (A n).map (j (TopPair.of i hi)).op =
      (A n).map (j (TopPair.of i' hi')).op ≫ (A n).map (incl.map fY).op :=
    ((A n).map_comp _ _).symm.trans
      ((congrArg (fun f => (A n).map f.op) h1).trans ((A n).map_comp _ _))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (d n).app (op (TopPair.of k hk))) e1).trans
      ((Category.assoc _ _ _).trans
        ((congrArg ((A n).map (j (TopPair.of i' hi')).op ≫ ·) h2).trans
          (Category.assoc _ _ _).symm)))

section Exact

variable
  (h₁ : ∀ (n : ℤ) (P : TopPair.{u}),
    Function.Exact ((A n).map (j P).op).hom ((A n).map (incl.map P.map).op).hom)
  (h₂ : ∀ (n : ℤ) (P : TopPair.{u}),
    Function.Exact ((A n).map (incl.map P.map).op).hom ((d n).app (op P)).hom)
  (h₃ : ∀ (n : ℤ) (P : TopPair.{u}),
    Function.Exact ((d n).app (op P)).hom ((A (n + 1)).map (j P).op).hom)

include h₁ h₂ h₃ in
/-- The groups of a pair `(Y, Y)` are trivial. -/
theorem subsingleton_obj_diag (n : ℤ) (Y : TopCat.{u}) :
    Subsingleton ((A n).obj (op (diag.obj Y))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (sub_add_cancel n 1).symm⟩
  have hr : ∀ (l : ℤ) (y : (A l).obj (op (incl.obj Y))),
      ((A l).map (incl.map (diag.obj Y).map).op).hom y = y := fun l y =>
    congrArg (fun g : (A l).obj (op (incl.obj Y)) ⟶ (A l).obj (op (incl.obj Y)) => g.hom y)
      ((congrArg (fun f => (A l).map f.op) (incl.map_id Y)).trans ((A l).map_id _))
  have hd : ∀ y : (A m).obj (op (incl.obj Y)), ((d m).app (op (diag.obj Y))).hom y = 0 :=
    fun y => (h₂ m (diag.obj Y) y).2 ⟨y, hr m y⟩
  have hz : ∀ w : (A (m + 1)).obj (op (diag.obj Y)), w = 0 := by
    intro w
    have hp : ((A (m + 1)).map (j (diag.obj Y)).op).hom w = 0 :=
      (hr (m + 1) _).symm.trans ((h₁ (m + 1) (diag.obj Y) _).2 ⟨w, rfl⟩)
    obtain ⟨y, rfl⟩ := (h₃ m (diag.obj Y) w).1 hp
    exact hd y
  exact ⟨fun w w' => (hz w).trans (hz w').symm⟩

omit hi hk in
private theorem r_r_apply (n : ℤ) (x : (A n).obj (op (incl.obj X))) :
    ((A n).map (incl.map i).op).hom (((A n).map (incl.map k).op).hom x) =
      ((A n).map (incl.map (i ≫ k)).op).hom x :=
  (map_map_apply A n (incl.map i) (incl.map k) x).trans
    (congrArg (fun f => ((A n).map f.op).hom x) (incl.map_comp i k).symm)

private theorem p_a_apply (n : ℤ) (w : (A n).obj (op (TopPair.of k hk))) :
    ((A n).map (j (TopPair.of (i ≫ k) (hk.comp hi))).op).hom
        (((A n).map
          (TopPair.ofHom (X := TopPair.of (i ≫ k) (hk.comp hi)) (Y := TopPair.of k hk)
            (𝟙 X) i).op).hom w) =
      ((A n).map (j (TopPair.of k hk)).op).hom w := by
  have e : j (TopPair.of (i ≫ k) (hk.comp hi)) ≫
      (TopPair.ofHom (X := TopPair.of (i ≫ k) (hk.comp hi)) (Y := TopPair.of k hk) (𝟙 X) i) =
        j (TopPair.of k hk) := by
    ext x <;> first | rfl | cases x
  exact (map_map_apply A n _ _ w).trans (congrArg (fun f => ((A n).map f.op).hom w) e)

private theorem p_b_apply (n : ℤ) (v : (A n).obj (op (TopPair.of (i ≫ k) (hk.comp hi)))) :
    ((A n).map (j (TopPair.of i hi)).op).hom
        (((A n).map
          (TopPair.ofHom (X := TopPair.of i hi) (Y := TopPair.of (i ≫ k) (hk.comp hi))
            k (𝟙 Z)).op).hom v) =
      ((A n).map (incl.map k).op).hom
        (((A n).map (j (TopPair.of (i ≫ k) (hk.comp hi))).op).hom v) := by
  have e : j (TopPair.of i hi) ≫
      (TopPair.ofHom (X := TopPair.of i hi) (Y := TopPair.of (i ≫ k) (hk.comp hi)) k (𝟙 Z)) =
        incl.map k ≫ j (TopPair.of (i ≫ k) (hk.comp hi)) := by
    ext x <;> rfl
  exact ((map_map_apply A n _ _ v).trans
    (congrArg (fun f => ((A n).map f.op).hom v) e)).trans (map_map_apply A n _ _ v).symm

private theorem a_d_apply (n : ℤ) (y : (A n).obj (op (incl.obj Y))) :
    ((A (n + 1)).map
        (TopPair.ofHom (X := TopPair.of (i ≫ k) (hk.comp hi)) (Y := TopPair.of k hk)
          (𝟙 X) i).op).hom
        (((d n).app (op (TopPair.of k hk))).hom y) =
      ((d n).app (op (TopPair.of (i ≫ k) (hk.comp hi)))).hom
        (((A n).map (incl.map i).op).hom y) :=
  (d_map_apply A d n
    (TopPair.ofHom (X := TopPair.of (i ≫ k) (hk.comp hi)) (Y := TopPair.of k hk) (𝟙 X) i) y).symm

private theorem b_d_apply (n : ℤ) (z : (A n).obj (op (incl.obj Z))) :
    ((A (n + 1)).map
        (TopPair.ofHom (X := TopPair.of i hi) (Y := TopPair.of (i ≫ k) (hk.comp hi))
          k (𝟙 Z)).op).hom
        (((d n).app (op (TopPair.of (i ≫ k) (hk.comp hi)))).hom z) =
      ((d n).app (op (TopPair.of i hi))).hom z :=
  (d_map_apply A d n
    (TopPair.ofHom (X := TopPair.of i hi) (Y := TopPair.of (i ≫ k) (hk.comp hi))
      k (𝟙 Z)) z).symm.trans
    (congrArg (fun g : (A n).obj (op (incl.obj Z)) ⟶ (A n).obj (op (incl.obj Z)) =>
        ((d n).app (op (TopPair.of i hi))).hom (g.hom z))
      ((congrArg (fun f => (A n).map f.op) (incl.map_id Z)).trans ((A n).map_id _)))

include h₁ h₂ h₃ in
private theorem b_a_apply (n : ℤ) (w : (A n).obj (op (TopPair.of k hk))) :
    ((A n).map
        (TopPair.ofHom (X := TopPair.of i hi) (Y := TopPair.of (i ≫ k) (hk.comp hi))
          k (𝟙 Z)).op).hom
        (((A n).map
          (TopPair.ofHom (X := TopPair.of (i ≫ k) (hk.comp hi)) (Y := TopPair.of k hk)
            (𝟙 X) i).op).hom w) =
      0 := by
  have := subsingleton_obj_diag A d h₁ h₂ h₃ n Y
  have e :
      (TopPair.ofHom (X := TopPair.of i hi) (Y := TopPair.of (i ≫ k) (hk.comp hi)) k (𝟙 Z)) ≫
        (TopPair.ofHom (X := TopPair.of (i ≫ k) (hk.comp hi)) (Y := TopPair.of k hk) (𝟙 X) i) =
      TopPair.ofHom (X := TopPair.of i hi) (Y := diag.obj Y) (𝟙 Y) i ≫
        TopPair.ofHom (X := diag.obj Y) (Y := TopPair.of k hk) k (𝟙 Y) := by
    ext x <;> rfl
  refine ((map_map_apply A n _ _ w).trans
    (congrArg (fun f => ((A n).map f.op).hom w) e)).trans
      ((map_map_apply A n _ _ w).symm.trans ?_)
  rw [Subsingleton.elim (((A n).map (TopPair.ofHom (X := diag.obj Y)
    (Y := TopPair.of k hk) k (𝟙 Y)).op).hom w) 0, map_zero]

include h₁ h₂ h₃ in
/-- Exactness of the sequence of a triple at `Aⁿ(X, Z)`. -/
theorem exact₁ (n : ℤ) :
    Function.Exact
      ((A n).map
        (TopPair.ofHom (X := TopPair.of (i ≫ k) (hk.comp hi)) (Y := TopPair.of k hk)
          (𝟙 X) i).op).hom
      ((A n).map
        (TopPair.ofHom (X := TopPair.of i hi) (Y := TopPair.of (i ≫ k) (hk.comp hi))
          k (𝟙 Z)).op).hom := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (sub_add_cancel n 1).symm⟩
  intro x
  refine ⟨fun hx => ?_, ?_⟩
  · have h0 : ((A (m + 1)).map (incl.map k).op).hom
        (((A (m + 1)).map (j (TopPair.of (i ≫ k) (hk.comp hi))).op).hom x) = 0 :=
      (p_b_apply A i k hi hk (m + 1) x).symm.trans ((congrArg _ hx).trans (map_zero _))
    obtain ⟨w, hw⟩ := (h₁ (m + 1) (TopPair.of k hk) _).1 h0
    have hxw := sub_eq_zero.2 ((p_a_apply A i k hi hk (m + 1) w).trans hw).symm
    obtain ⟨z, hz⟩ := (h₃ m (TopPair.of (i ≫ k) (hk.comp hi)) _).1
      ((map_sub _ x _).trans hxw)
    have h2 : ((d m).app (op (TopPair.of i hi))).hom z = 0 :=
      (b_d_apply A d i k hi hk m z).symm.trans ((congrArg _ hz).trans ((map_sub _ _ _).trans
        (sub_eq_zero.2 (hx.trans (b_a_apply A d i k hi hk h₁ h₂ h₃ (m + 1) w).symm))))
    obtain ⟨y, rfl⟩ := (h₂ m (TopPair.of i hi) z).1 h2
    refine ⟨w + ((d m).app (op (TopPair.of k hk))).hom y, ?_⟩
    exact (map_add _ _ _).trans ((congrArg (_ + ·) ((a_d_apply A d i k hi hk m y).trans hz)).trans
      (add_sub_cancel _ _))
  · rintro ⟨w, rfl⟩
    exact b_a_apply A d i k hi hk h₁ h₂ h₃ (m + 1) w

include h₁ h₂ h₃ in
/-- Exactness of the sequence of a triple at `Aⁿ(Y, Z)`. -/
theorem exact₂ (n : ℤ) :
    Function.Exact
      ((A n).map
        (TopPair.ofHom (X := TopPair.of i hi) (Y := TopPair.of (i ≫ k) (hk.comp hi))
          k (𝟙 Z)).op).hom
      (δ A d i k hi hk n).hom := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (sub_add_cancel n 1).symm⟩
  intro y'
  refine ⟨fun hy => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (h₂ (m + 1) (TopPair.of k hk) _).1 hy
    have h0 : ((A (m + 1)).map (incl.map (i ≫ k)).op).hom x = 0 :=
      (r_r_apply A i k (m + 1) x).symm.trans ((congrArg _ hx).trans
        ((h₁ (m + 1) (TopPair.of i hi) _).2 ⟨y', rfl⟩))
    obtain ⟨v, hv⟩ := (h₁ (m + 1) (TopPair.of (i ≫ k) (hk.comp hi)) x).1 h0
    have hyv := sub_eq_zero.2
      (hx.symm.trans ((congrArg _ hv.symm).trans (p_b_apply A i k hi hk (m + 1) v).symm))
    obtain ⟨z, hz⟩ := (h₃ m (TopPair.of i hi) _).1 ((map_sub _ y' _).trans hyv)
    refine ⟨v + ((d m).app (op (TopPair.of (i ≫ k) (hk.comp hi)))).hom z, ?_⟩
    exact (map_add _ _ _).trans ((congrArg (_ + ·) ((b_d_apply A d i k hi hk m z).trans hz)).trans
      (add_sub_cancel _ _))
  · rintro ⟨v, rfl⟩
    exact (congrArg _ (p_b_apply A i k hi hk (m + 1) v)).trans
      ((h₂ (m + 1) (TopPair.of k hk) _).2 ⟨_, rfl⟩)

include h₁ h₂ h₃ in
/-- Exactness of the sequence of a triple at `Aⁿ⁺¹(X, Y)`. -/
theorem exact₃ (n : ℤ) :
    Function.Exact (δ A d i k hi hk n).hom
      ((A (n + 1)).map
        (TopPair.ofHom (X := TopPair.of (i ≫ k) (hk.comp hi)) (Y := TopPair.of k hk)
          (𝟙 X) i).op).hom := by
  intro w
  refine ⟨fun hw => ?_, ?_⟩
  · have h0 : ((A (n + 1)).map (j (TopPair.of k hk)).op).hom w = 0 :=
      (p_a_apply A i k hi hk (n + 1) w).symm.trans ((congrArg _ hw).trans (map_zero _))
    obtain ⟨(y : (A n).obj (op (incl.obj Y))), rfl⟩ := (h₃ n (TopPair.of k hk) w).1 h0
    have h1 : ((d n).app (op (TopPair.of (i ≫ k) (hk.comp hi)))).hom
        (((A n).map (incl.map i).op).hom y) = 0 :=
      (a_d_apply A d i k hi hk n y).symm.trans hw
    obtain ⟨x, hx⟩ := (h₂ n (TopPair.of (i ≫ k) (hk.comp hi)) _).1 h1
    have h2 : ((A n).map (incl.map i).op).hom (y - ((A n).map (incl.map k).op).hom x) = 0 :=
      (map_sub _ _ _).trans (sub_eq_zero.2 (hx.symm.trans (r_r_apply A i k n x).symm))
    obtain ⟨y', hy'⟩ := (h₁ n (TopPair.of i hi) _).1 h2
    refine ⟨y', ?_⟩
    exact (congrArg _ hy').trans ((map_sub _ _ _).trans
      (sub_eq_self.2 ((h₂ n (TopPair.of k hk) _).2 ⟨x, rfl⟩)))
  · rintro ⟨y', rfl⟩
    exact (a_d_apply A d i k hi hk n _).trans
      ((congrArg _ ((h₁ n (TopPair.of i hi) _).2 ⟨y', rfl⟩)).trans (map_zero _))

end Exact

end TopPair.TripleSequence

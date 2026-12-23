import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Constructor

/-!
# Symmetric spectra of simplicial sets, simplex by simplex

The calculus of a symmetric spectrum in terms of the simplices of its levels: base points, the
action of bijections of finite sets, and the structure maps. A symmetric spectrum, and a morphism
of them, can be given in these terms.

## Main definitions

* `ComplementaryLemmas.SymmetricSmash.pt`, `ComplementaryLemmas.SymmetricSmash.mv`,
  `ComplementaryLemmas.SymmetricSmash.st`: base points, bijections and structure maps on simplices.
* `ComplementaryLemmas.SymmetricSmash.Elements`: the data of a symmetric spectrum on simplices.
* `ComplementaryLemmas.SymmetricSmash.homOf`: a morphism from its values on simplices.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Equiv.Perm
open SSet.SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas.SymmetricSmash

/-! ### Block sums of bijections -/

/-- The block sum of two bijections. -/
def blk {a b c d : ℕ} (e : Fin a ≃ Fin b) (f : Fin c ≃ Fin d) : Fin (a + c) ≃ Fin (b + d) :=
  (finSumFinEquiv.symm.trans (e.sumCongr f)).trans finSumFinEquiv

/-- The value of a block sum. -/
theorem blk_coe {a b c d : ℕ} (e : Fin a ≃ Fin b) (f : Fin c ≃ Fin d) (i : Fin (a + c)) :
    (blk e f i : ℕ) = if h : (i : ℕ) < a then (e ⟨i, h⟩ : ℕ) else b + (f ⟨i - a, by omega⟩ : ℕ) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [blk]
  · simp [blk]

/-- Two bijections of finite ordinals with the same values are equal. -/
theorem equiv_ext {a b : ℕ} {e f : Fin a ≃ Fin b} (h : ∀ i, (e i : ℕ) = f i) : e = f :=
  Equiv.ext fun i => Fin.ext (h i)

/-- Block sums compose. -/
theorem blk_trans {a b c d a' b' : ℕ} (e : Fin a ≃ Fin b) (f : Fin c ≃ Fin d) (e' : Fin b ≃ Fin a')
    (f' : Fin d ≃ Fin b') : (blk e f).trans (blk e' f') = blk (e.trans e') (f.trans f') :=
  Equiv.ext fun i => by
    simp only [blk, Equiv.trans_apply, Equiv.symm_apply_apply]
    rcases finSumFinEquiv.symm i with j | j <;> rfl

/-- The block sum of identities. -/
theorem blk_refl (a c : ℕ) : blk (Equiv.refl (Fin a)) (Equiv.refl (Fin c)) = Equiv.refl _ :=
  Equiv.ext fun i => by simp [blk]

/-- A bijection, extended by one fixed last letter. -/
abbrev up {a b : ℕ} (e : Fin a ≃ Fin b) : Fin (a + 1) ≃ Fin (b + 1) :=
  blk e (Equiv.refl (Fin 1))

/-- The exchange of the last two letters. -/
abbrev swp (n : ℕ) : Fin (n + 2) ≃ Fin (n + 2) :=
  blk (Equiv.refl (Fin n)) (Equiv.swap (0 : Fin 2) 1)

/-! ### The calculus of simplices -/

section

variable (X Y : SSet.SymmetricSpectrum.{u})

/-- The base point of a level. -/
def pt (n : ℕ) (k : SimplexCategoryᵒᵖ) : (X.X n).obj k :=
  (X.base n).app k PUnit.unit

variable {X Y} {n a b c : ℕ} {k k' : SimplexCategoryᵒᵖ}

/-- The structure map on simplices. -/
def st (x : (X.X n).obj k) (t : (Δ[1] : SSet.{u}).obj k) : (X.X (n + 1)).obj k :=
  (X.σ n).app k ⟨x, t⟩

/-- The action of a bijection of finite ordinals on simplices. -/
def mv (e : Fin a ≃ Fin b) (x : (X.X a).obj k) : (X.X b).obj k :=
  match b, (Fin.equiv_iff_eq.1 ⟨e⟩ : a = b), e with
  | _, rfl, e => (X.act a e).hom.app k x

/-- The identity acts trivially. -/
@[simp]
theorem mv_refl (x : (X.X n).obj k) : mv (Equiv.refl _) x = x :=
  act_one_app X n k x

/-- The action is functorial. -/
theorem mv_mv (e : Fin a ≃ Fin b) (f : Fin b ≃ Fin c) (x : (X.X a).obj k) :
    mv f (mv e x) = mv (e.trans f) x := by
  obtain rfl : a = b := Fin.equiv_iff_eq.1 ⟨e⟩
  obtain rfl : a = c := Fin.equiv_iff_eq.1 ⟨f⟩
  exact (act_mul_app X a f e k x).symm

/-- A bijection and its inverse. -/
theorem mv_symm_mv (e : Fin a ≃ Fin b) (x : (X.X a).obj k) : mv e.symm (mv e x) = x := by
  rw [mv_mv, Equiv.self_trans_symm, mv_refl]

/-- A bijection and its inverse. -/
theorem mv_mv_symm (e : Fin a ≃ Fin b) (x : (X.X b).obj k) : mv e (mv e.symm x) = x := by
  rw [mv_mv, Equiv.symm_trans_self, mv_refl]

/-- The simplicial operators commute with the bijections. -/
theorem map_mv (e : Fin a ≃ Fin b) (θ : k ⟶ k') (x : (X.X a).obj k) :
    (X.X b).map θ (mv e x) = mv e ((X.X a).map θ x) := by
  obtain rfl : a = b := Fin.equiv_iff_eq.1 ⟨e⟩
  exact map_app (X.act a e).hom θ x

/-- The simplicial operators keep the base points. -/
theorem map_pt (θ : k ⟶ k') : (X.X n).map θ (pt X n k) = pt X n k' :=
  map_app (X.base n) θ PUnit.unit

/-- The simplicial operators commute with the structure maps. -/
theorem map_st (θ : k ⟶ k') (x : (X.X n).obj k) (t : (Δ[1] : SSet.{u}).obj k) :
    (X.X (n + 1)).map θ (st x t) = st ((X.X n).map θ x) ((Δ[1] : SSet.{u}).map θ t) :=
  map_app (X.σ n) θ (x, t)

/-- The bijections keep the base points. -/
theorem mv_pt (e : Fin a ≃ Fin b) : mv e (pt X a k) = pt X b k := by
  obtain rfl : a = b := Fin.equiv_iff_eq.1 ⟨e⟩
  exact app_eq (X.act_base a e) k PUnit.unit

/-- The structure maps keep the base points. -/
theorem st_pt (t : (Δ[1] : SSet.{u}).obj k) : st (pt X n k) t = pt X (n + 1) k :=
  app_eq (X.σ_base n) k ⟨PUnit.unit, t⟩

/-- The structure maps collapse the boundary of the interval. -/
theorem st_boundary (x : (X.X n).obj k) {t : (Δ[1] : SSet.{u}).obj k}
    (ht : t ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k) : st x t = pt X (n + 1) k :=
  app_eq (X.σ_boundary n) k ⟨x, ⟨t, ht⟩⟩

/-- The structure maps are equivariant. -/
theorem st_mv (e : Fin a ≃ Fin b) (x : (X.X a).obj k) (t : (Δ[1] : SSet.{u}).obj k) :
    st (mv e x) t = mv (up e) (st x t) := by
  obtain rfl : a = b := Fin.equiv_iff_eq.1 ⟨e⟩
  exact X.equivariant a 1 e 1 k x fun _ => t

/-- Two successive structure maps are symmetric. -/
theorem st_st (x : (X.X n).obj k) (s t : (Δ[1] : SSet.{u}).obj k) :
    st (st x s) t = mv (swp n) (st (st x t) s) := by
  have h := X.equivariant n 2 1 (Equiv.swap 0 1) k x ![t, s]
  rw [act_one_app] at h
  exact h

/-- Morphisms keep the base points. -/
theorem hom_pt (f : X ⟶ Y) (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    (Hom.app f n).app k (pt X n k) = pt Y n k :=
  app_eq (Hom.base f n) k PUnit.unit

/-- Morphisms commute with the bijections. -/
theorem hom_mv (f : X ⟶ Y) (e : Fin a ≃ Fin b) (x : (X.X a).obj k) :
    (Hom.app f b).app k (mv e x) = mv e ((Hom.app f a).app k x) := by
  obtain rfl : a = b := Fin.equiv_iff_eq.1 ⟨e⟩
  exact app_eq (Hom.act f a e) k x

/-- Morphisms commute with the structure maps. -/
theorem hom_st (f : X ⟶ Y) (x : (X.X n).obj k) (t : (Δ[1] : SSet.{u}).obj k) :
    (Hom.app f (n + 1)).app k (st x t) = st ((Hom.app f n).app k x) t :=
  app_eq (Hom.σ f n) k ⟨x, t⟩

/-- Morphisms with the same values are equal. -/
theorem hom_ext_app {f g : X ⟶ Y}
    (h : ∀ n k x, (Hom.app f n).app k x = (Hom.app g n).app k x) : f = g :=
  Hom.ext (funext fun n => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ (h n k)))

/-- A morphism from its values on simplices. -/
def homOf (f : ∀ n k, (X.X n).obj k → (Y.X n).obj k)
    (map : ∀ n {k k'} (θ : k ⟶ k') x, (Y.X n).map θ (f n k x) = f n k' ((X.X n).map θ x))
    (base : ∀ n k, f n k (pt X n k) = pt Y n k)
    (act : ∀ n k (γ : Equiv.Perm (Fin n)) x, f n k (mv γ x) = mv γ (f n k x))
    (σ : ∀ n k x t, f (n + 1) k (st x t) = st (f n k x) t) : X ⟶ Y where
  app n :=
    { app k := TypeCat.ofHom (f n k)
      naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => (map n θ x).symm }
  base n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ => base n k)
  act n γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => act n k γ x)
  σ n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => σ n k x.1 x.2)

end

/-! ### Spectra from simplices -/

/-- The data of a symmetric spectrum, given on simplices. -/
structure Elements where
  /-- The levels. -/
  X : ℕ → SSet.{u}
  /-- The base points. -/
  pt : ∀ n k, (X n).obj k
  /-- The action of the permutations. -/
  ac : ∀ {n k}, Equiv.Perm (Fin n) → (X n).obj k → (X n).obj k
  /-- The structure maps. -/
  st : ∀ {n k}, (X n).obj k → (Δ[1] : SSet.{u}).obj k → (X (n + 1)).obj k
  /-- The operators keep the base points. -/
  map_pt : ∀ n {k k'} (θ : k ⟶ k'), (X n).map θ (pt n k) = pt n k'
  /-- The operators commute with the permutations. -/
  map_ac : ∀ n {k k'} (θ : k ⟶ k') γ (x : (X n).obj k), (X n).map θ (ac γ x) = ac γ ((X n).map θ x)
  /-- The operators commute with the structure maps. -/
  map_st : ∀ n {k k'} (θ : k ⟶ k') (x : (X n).obj k) t,
    (X (n + 1)).map θ (st x t) = st ((X n).map θ x) ((Δ[1] : SSet.{u}).map θ t)
  /-- The identity acts trivially. -/
  ac_one : ∀ n k (x : (X n).obj k), ac 1 x = x
  /-- The action is multiplicative. -/
  ac_mul : ∀ n k γ δ (x : (X n).obj k), ac (γ * δ) x = ac γ (ac δ x)
  /-- The permutations keep the base points. -/
  ac_pt : ∀ n k (γ : Equiv.Perm (Fin n)), ac γ (pt n k) = pt n k
  /-- The structure maps keep the base points. -/
  st_pt : ∀ n k t, st (pt n k) t = pt (n + 1) k
  /-- The structure maps collapse the boundary of the interval. -/
  st_boundary : ∀ n k (x : (X n).obj k) t, t ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k →
    st x t = pt (n + 1) k
  /-- The structure maps are equivariant. -/
  st_ac : ∀ n k γ (x : (X n).obj k) t, st (ac γ x) t = ac (up γ) (st x t)
  /-- Two successive structure maps are symmetric. -/
  st_st : ∀ n k (x : (X n).obj k) s t, st (st x s) t = ac (swp n) (st (st x t) s)

namespace Elements

variable (D : Elements.{u})

/-- A permutation, as a map of levels. -/
def acHom (n : ℕ) (γ : Equiv.Perm (Fin n)) : D.X n ⟶ D.X n where
  app _ := TypeCat.ofHom (D.ac γ)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => (D.map_ac n θ γ x).symm

/-- The permutations act by automorphisms. -/
def action (n : ℕ) : Equiv.Perm (Fin n) →* Aut (D.X n) where
  toFun γ :=
    { hom := D.acHom n γ
      inv := D.acHom n γ⁻¹
      hom_inv_id := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x =>
        (D.ac_mul n k _ _ x).symm.trans (by rw [inv_mul_cancel]; exact D.ac_one n k x))
      inv_hom_id := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x =>
        (D.ac_mul n k _ _ x).symm.trans (by rw [mul_inv_cancel]; exact D.ac_one n k x)) }
  map_one' := Iso.ext (NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ (D.ac_one n k)))
  map_mul' γ δ := Iso.ext (NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _
    (D.ac_mul n k γ δ)))

/-- The symmetric spectrum. -/
def spectrum : SSet.SymmetricSpectrum.{u} :=
  ofSwap D.X
    (fun n =>
      { app k := TypeCat.ofHom fun _ => D.pt n k
        naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun _ => (D.map_pt n θ).symm })
    D.action
    (fun n γ => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ => D.ac_pt n k γ))
    (fun n =>
      { app _ := TypeCat.ofHom fun x => D.st x.1 x.2
        naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => (D.map_st n θ x.1 x.2).symm })
    (fun n => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x =>
      D.st_pt n k x.2))
    (fun n => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x =>
      D.st_boundary n k x.1 _ x.2.2))
    (fun n γ k x t => D.st_ac n k γ x t)
    (fun n k x s t => D.st_st n k x s t)

end Elements

end ComplementaryLemmas.SymmetricSmash

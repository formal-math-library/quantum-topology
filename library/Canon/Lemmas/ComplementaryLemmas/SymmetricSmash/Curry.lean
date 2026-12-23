import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Extension
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Functor

/-!
# The smash product and the spectrum of maps are adjoint

## Main definitions

* `ComplementaryLemmas.SymmetricSmash.curryEquiv`: maps from `A ∧ X` to `E` are maps from `X` to the
  spectrum of maps from `A` to `E`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Equiv.Perm
open SSet.SymmetricSpectrum FoundationalLemmas

noncomputable section

namespace ComplementaryLemmas.SymmetricSmash

variable {A B X X' E E' : SSet.SymmetricSpectrum.{u}} {p q : ℕ} {k k' : SimplexCategoryᵒᵖ}

/-- A value of a bimorphism in an equal level. -/
theorem bimorphism_app (b : Bimorphism A X E) {n : ℕ} (h : p + q = n) (a : (A.X p).obj k)
    (x : (X.X q).obj k) : (b.b p q n h).app k (a, x) =
      mv (finCongr h) ((b.b p q (p + q) rfl).app k (a, x)) := by
  subst h
  exact (mv_refl _).symm

/-- The simplices `a ∧ x` are natural. -/
theorem map_pair (θ : k ⟶ k') (a : (A.X p).obj k) (x : (X.X q).obj k) :
    ((smash A X).X (p + q)).map θ (pair A X a x) = pair A X ((A.X p).map θ a) ((X.X q).map θ x) :=
  map_app ((univ A X).b p q (p + q) rfl) θ (a, x)

/-- A base point on the left. -/
theorem pair_pt_left (x : (X.X q).obj k) : pair A X (pt A p k) x = pt (smash A X) (p + q) k :=
  app_eq ((univ A X).base_left p q (p + q) rfl) k (PUnit.unit, x)

/-- A base point on the right. -/
theorem pair_pt_right (a : (A.X p).obj k) : pair A X a (pt X q k) = pt (smash A X) (p + q) k :=
  app_eq ((univ A X).base_right p q (p + q) rfl) k (a, PUnit.unit)

/-- The simplices `a ∧ x` are equivariant. -/
theorem pair_mv (γ : Equiv.Perm (Fin p)) (δ : Equiv.Perm (Fin q)) (a : (A.X p).obj k)
    (x : (X.X q).obj k) : pair A X (mv γ a) (mv δ x) = mv (blk γ δ) (pair A X a x) :=
  app_eq ((univ A X).equivariant p q (p + q) rfl γ δ) k (a, x)

/-- The structure maps in the second factor. -/
theorem pair_st_right (a : (A.X p).obj k) (x : (X.X q).obj k) (t : (Δ[1] : SSet.{u}).obj k) :
    pair A X a (st x t) = st (pair A X a x) t :=
  app_eq ((univ A X).σ_right p q) k (a, x, t)

/-- The permutation in the compatibility of a bimorphism with the structure maps of its first
factor moves a letter back. -/
theorem finCongr_trans_blockSum (p q : ℕ) :
    (finCongr (Nat.add_right_comm p 1 q)).trans (blockSum p (q + 1)
      (1, blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q))) = (turn p q).symm := by
  refine Equiv.ext fun i => (turn p q).injective (Fin.ext ?_)
  have := i.isLt
  simp only [Equiv.apply_symm_apply, Equiv.trans_apply, turn_coe, SymmetricRing.blockSum_val,
    SymmetricRing.blockShuffleTo_val, Equiv.Perm.one_apply, finCongr_apply, Fin.val_cast]
  split_ifs <;> omega

/-- The structure maps in the first factor. -/
theorem pair_st_left (a : (A.X p).obj k) (x : (X.X q).obj k) (t : (Δ[1] : SSet.{u}).obj k) :
    pair A X (st a t) x = mv (turn p q) (st (pair A X a x) t) := by
  have h : st (pair A X a x) t = mv (blockSum p (q + 1) (1, blockShuffleTo 1 q (q + 1)
      (Nat.add_comm 1 q))) (((univ A X).b (p + 1) q (p + q + 1)
        (Nat.add_right_comm p 1 q)).app k (st a t, x)) :=
    app_eq ((univ A X).σ_left p q) k ((a, x), t)
  rw [h, bimorphism_app, mv_mv (finCongr _), finCongr_trans_blockSum, mv_mv_symm]
  rfl

/-! ### The adjunction -/

/-- A simplex of the second factor, as a simplex of the spectrum of maps. -/
def curryFamily (f : smash A X ⟶ E) (x : (X.X q).obj k) : Family A E q k where
  f {m k'} θ a := (Hom.app f (m + q)).app k' (pair A X a ((X.X q).map θ x))
  map θ η a := (map_app (Hom.app f _) η _).trans (congrArg _ ((map_pair η a _).trans
    (congrArg (pair A X _) (Functor.map_comp_apply (X.X q) θ η x).symm)))
  base _ k' θ := (congrArg _ (pair_pt_left _)).trans (hom_pt f _ k')
  act θ δ a := by
    refine Eq.trans (congrArg _ ?_) (hom_mv f (blk δ (Equiv.refl (Fin q))) _)
    exact (congrArg (pair A X (mv δ a)) (mv_refl _).symm).trans (pair_mv δ (Equiv.refl _) a _)
  σ θ a t := (congrArg _ (pair_st_left a _ t)).trans ((hom_mv f _ _).trans
    (congrArg _ (hom_st f _ t)))

/-- A map out of a smash product, as a map into the spectrum of maps. -/
def curry (f : smash A X ⟶ E) : X ⟶ homSpectrum A E :=
  homOf (fun _ _ x => curryFamily f x)
    (fun q k k' η x => val_ext fun m k'' θ a => congrArg (fun z => (Hom.app f (m + q)).app k''
      (pair A X a z)) (Functor.map_comp_apply (X.X q) η θ x))
    (fun q k => val_ext fun m k' θ a => by
      refine Eq.trans (congrArg ((Hom.app f (m + q)).app k') ?_) (hom_pt f (m + q) k')
      exact (congrArg (pair A X a) (map_pt θ)).trans (pair_pt_right a))
    (fun q k γ x => val_ext fun m k' θ a => by
      refine Eq.trans (congrArg ((Hom.app f (m + q)).app k') ?_)
        (hom_mv f (blk (Equiv.refl (Fin m)) γ) _)
      refine (congrArg (pair A X a) (map_mv γ θ x)).trans ?_
      exact (congrArg (fun z => pair A X z _) (mv_refl a).symm).trans
        (pair_mv (Equiv.refl _) γ a _))
    (fun q k x t => val_ext fun m k' θ a => by
      refine Eq.trans (congrArg ((Hom.app f (m + q + 1)).app k') ?_)
        (hom_st f (pair A X a ((X.X q).map θ x)) ((Δ[1] : SSet.{u}).map θ t))
      exact (congrArg (pair A X a) (map_st θ x t)).trans (pair_st_right a _ _))

/-- The values of a map into the spectrum of maps on the structure maps of its source. -/
theorem eval_hom_st (g : X ⟶ homSpectrum A E) (a : (A.X p).obj k) (x : (X.X q).obj k)
    (t : (Δ[1] : SSet.{u}).obj k) :
    eval (Hom.app g (q + 1)) a (st x t) = st (eval (Hom.app g q) a x) t :=
  (congrArg (fun φ => val φ (𝟙 k) a) (hom_st g x t)).trans ((val_st _ t (𝟙 k) a).trans
    (congrArg (st _) (Functor.map_id_apply (Δ[1] : SSet.{u}) k t)))

/-- The values of a map into the spectrum of maps, with the structure maps of the first factor. -/
theorem st_eval (g : X ⟶ homSpectrum A E) (a : (A.X p).obj k) (x : (X.X q).obj k)
    (t : (Δ[1] : SSet.{u}).obj k) : st (eval (Hom.app g q) a x) t =
      mv (blockSum p (q + 1) (1, blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)))
        (mv (finCongr (Nat.add_right_comm p 1 q)) (eval (Hom.app g q) (st a t) x)) := by
  rw [mv_mv, finCongr_trans_blockSum, eval_st, mv_symm_mv]

/-- A map into the spectrum of maps, as a bimorphism. -/
def uncurryBimorphism (g : X ⟶ homSpectrum A E) : Bimorphism A X E where
  b p q n h :=
    { app k := TypeCat.ofHom fun x => mv (finCongr h) (eval (Hom.app g q) x.1 x.2)
      naturality k k' θ := ConcreteCategory.hom_ext _ _ fun x =>
        ((map_mv (finCongr h) θ _).trans (congrArg _ (map_eval (Hom.app g q) θ x.1 x.2))).symm }
  base_left p q n h := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x =>
    (congrArg (mv (finCongr h)) (eval_pt (Hom.app g q) x.2)).trans (mv_pt (finCongr h)))
  base_right p q n h := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x =>
    (congrArg (fun φ => mv (finCongr h) (val φ (𝟙 k) x.1)) (hom_pt g q k)).trans
      (mv_pt (finCongr h)))
  equivariant p q n h γ δ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => by
    subst h
    have h := eval_act (ρ := MonoidHom.id _) (τ := X.act q) (f := Hom.app g q)
      (fun δ => Hom.act g q δ) γ δ x.1 x.2
    refine (mv_refl _).trans (h.trans ?_)
    exact congrArg (mv (blk γ δ)) (mv_refl _).symm)
  σ_right p q := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x =>
    (mv_refl (eval (Hom.app g (q + 1)) x.1 (st x.2.1 x.2.2))).trans
      ((eval_hom_st g x.1 x.2.1 x.2.2).trans (congrArg (fun z => st z x.2.2) (mv_refl _).symm)))
  σ_left p q := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x =>
    (congrArg (fun z => st z x.2) (mv_refl _)).trans (st_eval g x.1.1 x.1.2 x.2))

/-- A map into the spectrum of maps, as a map out of a smash product. -/
def uncurry (g : X ⟶ homSpectrum A E) : smash A X ⟶ E :=
  (homEquiv A X E).symm (uncurryBimorphism g)

/-- The values of the map out of a smash product. -/
theorem uncurry_pair (g : X ⟶ homSpectrum A E) (a : (A.X p).obj k) (x : (X.X q).obj k) :
    (Hom.app (uncurry g) (p + q)).app k (pair A X a x) = eval (Hom.app g q) a x :=
  (homEquiv_symm_pair _ a x).trans (mv_refl (eval (Hom.app g q) a x))

/-- Maps into the spectrum of maps with the same values are equal. -/
theorem hom_eval_ext {g g' : X ⟶ homSpectrum A E}
    (h : ∀ (p q : ℕ) k (a : (A.X p).obj k) (x : (X.X q).obj k),
      eval (Hom.app g q) a x = eval (Hom.app g' q) a x) : g = g' :=
  Hom.ext (funext fun q => eval_ext fun p k a x => h p q k a x)

/-- The values of a map out of a smash product. -/
theorem eval_curry (f : smash A X ⟶ E) (a : (A.X p).obj k) (x : (X.X q).obj k) :
    eval (Hom.app (curry f) q) a x = (Hom.app f (p + q)).app k (pair A X a x) :=
  congrArg (fun z => (Hom.app f (p + q)).app k (pair A X a z)) (Functor.map_id_apply (X.X q) k x)

/-- The smash product and the spectrum of maps are adjoint. -/
def curryEquiv (A X E : SSet.SymmetricSpectrum.{u}) : (smash A X ⟶ E) ≃ (X ⟶ homSpectrum A E) where
  toFun := curry
  invFun := uncurry
  left_inv f := smash_hom_ext fun _ _ _ a x => (uncurry_pair _ a x).trans (eval_curry f a x)
  right_inv g := hom_eval_ext fun _ _ _ a x => (eval_curry _ a x).trans (uncurry_pair g a x)

/-- A map into the spectrum of maps and its adjoint. -/
@[simp]
theorem curry_uncurry (g : X ⟶ homSpectrum A E) : curry (uncurry g) = g :=
  (curryEquiv A X E).apply_symm_apply g

/-- A map out of a smash product and its adjoint. -/
@[simp]
theorem uncurry_curry (f : smash A X ⟶ E) : uncurry (curry f) = f :=
  (curryEquiv A X E).symm_apply_apply f

/-- The adjunction is natural in the second factor. -/
theorem curry_whiskerLeft (f : X ⟶ X') (g : smash A X' ⟶ E) :
    curry (smashWhiskerLeft A f ≫ g) = f ≫ curry g :=
  hom_eval_ext fun p q k a x => (eval_curry _ a x).trans
    ((congrArg ((Hom.app g (p + q)).app k) (smashWhiskerLeft_pair f a x)).trans
      (eval_curry g a _).symm)

/-- The adjunction is natural in the first factor. -/
theorem curry_whiskerRight (i : A ⟶ B) (g : smash B X ⟶ E) :
    curry (smashWhiskerRight i X ≫ g) = curry g ≫ homRestrict i E :=
  hom_eval_ext fun p q k a x => (eval_curry _ a x).trans
    ((congrArg ((Hom.app g (p + q)).app k) (smashWhiskerRight_pair i a x)).trans
      (eval_curry g _ x).symm)

/-- The adjunction is natural in the target. -/
theorem curry_comp (g : smash A X ⟶ E) (f : E ⟶ E') :
    curry (g ≫ f) = curry g ≫ homCompose A f :=
  hom_eval_ext fun p q k a x => (eval_curry _ a x).trans
    (congrArg ((Hom.app f (p + q)).app k) (eval_curry g a x).symm)

end ComplementaryLemmas.SymmetricSmash

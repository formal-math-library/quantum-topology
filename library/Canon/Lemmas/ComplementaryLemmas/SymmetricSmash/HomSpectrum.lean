import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Turn

/-!
# The symmetric spectrum of maps between two symmetric spectra

A simplex of level `q` of the spectrum of maps from `Y` to `E` takes the simplices of level `m` of
`Y` to simplices of level `m + q` of `E`, naturally and compatibly with the permutations of the
first `m` letters and with the structure maps.

## Main definitions

* `ComplementaryLemmas.SymmetricSmash.homSpectrum`
* `ComplementaryLemmas.SymmetricSmash.homRestrict`, `ComplementaryLemmas.SymmetricSmash.homCompose`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open SSet.SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas.SymmetricSmash

/-! ### More on bijections of blocks -/

/-- The value of the bijection that moves the last letter. -/
theorem turn_coe (m q : ℕ) (i : Fin (m + q + 1)) :
    (turn m q i : ℕ) = if (i : ℕ) < m then (i : ℕ) else if (i : ℕ) < m + q then i + 1 else m := by
  induction i using Fin.lastCases with
  | last => simp
  | cast i =>
    induction i using Fin.addCases with
    | left i => simp
    | right i => rw [turn_natAdd]; simp; omega

/-- Extending the second block by one letter extends the sum by one letter. -/
theorem blk_up {m m' q q' : ℕ} (δ : Fin m ≃ Fin m') (ε : Fin q ≃ Fin q') :
    blk δ (up ε) = up (blk δ ε) :=
  equiv_ext fun i => by
    have := i.isLt
    simp only [up, blk_coe, Equiv.refl_apply]
    split_ifs <;> omega

/-- A bijection, extended by `q + 1` letters. -/
theorem blk_refl_add_one {m m' : ℕ} (δ : Fin m ≃ Fin m') (q : ℕ) :
    blk δ (Equiv.refl (Fin (q + 1))) = up (blk δ (Equiv.refl (Fin q))) :=
  (congrArg (blk δ) (blk_refl q 1).symm).trans (blk_up δ _)

/-- Exchanging the last two letters of the second block. -/
theorem blk_refl_swp (m q : ℕ) :
    blk (Equiv.refl (Fin m)) (swp q) = swp (m + q) :=
  equiv_ext fun i => by
    have := i.isLt
    simp only [swp, blk_coe, Equiv.refl_apply]
    split_ifs <;> first | omega | simp only [Nat.sub_sub, Nat.add_assoc]

/-- Moving a letter over `q + 1` letters. -/
theorem swp_trans_up_turn (m q : ℕ) : (swp (m + q)).trans (up (turn m q)) = turn m (q + 1) :=
  Equiv.ext fun i => Fin.ext <| by
    induction i using Fin.lastCases with
    | last =>
      rw [Equiv.trans_apply, swp_last, up_castSucc, turn_coe, Fin.val_castSucc, turn_coe]
      simp only [Fin.val_last]
      split_ifs <;> omega
    | cast i =>
      induction i using Fin.lastCases with
      | last =>
        rw [Equiv.trans_apply, swp_castSucc_last, up_last, turn_coe]
        simp
        omega
      | cast i =>
        rw [Equiv.trans_apply, swp_castSucc_castSucc, up_castSucc, turn_coe, Fin.val_castSucc,
          turn_coe]
        have := i.isLt
        simp only [Fin.val_castSucc]
        split_ifs <;> omega

/-! ### Families of simplices -/

variable {X Y E E' : SSet.SymmetricSpectrum.{u}}

variable (Y E) in
/-- A simplex of level `q` of the spectrum of maps from `Y` to `E`. -/
@[ext]
structure Family (q : ℕ) (k : SimplexCategoryᵒᵖ) where
  /-- The values, for each simplicial operator. -/
  f : ∀ {m k'}, (k ⟶ k') → (Y.X m).obj k' → (E.X (m + q)).obj k'
  /-- The values are natural. -/
  map : ∀ {m k' k''} (θ : k ⟶ k') (η : k' ⟶ k'') (y : (Y.X m).obj k'),
    (E.X (m + q)).map η (f θ y) = f (θ ≫ η) ((Y.X m).map η y)
  /-- The base points go to base points. -/
  base : ∀ m {k'} (θ : k ⟶ k'), f θ (pt Y m k') = pt E (m + q) k'
  /-- The values are equivariant in the first letters. -/
  act : ∀ {m k'} (θ : k ⟶ k') (δ : Equiv.Perm (Fin m)) (y : (Y.X m).obj k'),
    f θ (mv δ y) = mv (blk δ (Equiv.refl (Fin q))) (f θ y)
  /-- The values are compatible with the structure maps. -/
  σ : ∀ {m k'} (θ : k ⟶ k') (y : (Y.X m).obj k') (t : (Δ[1] : SSet.{u}).obj k'),
    f θ (st y t) = mv (turn m q) (st (f θ y) t)

namespace Family

variable {q : ℕ} {k k' : SimplexCategoryᵒᵖ}

/-- The simplicial operators. -/
def op (η : k ⟶ k') (φ : Family Y E q k) : Family Y E q k' where
  f θ y := φ.f (η ≫ θ) y
  map θ θ' y := by rw [φ.map, Category.assoc]
  base m _ θ := φ.base m _
  act θ := φ.act _
  σ θ := φ.σ _

variable (Y E q k) in
/-- The base point. -/
def star : Family Y E q k where
  f _ _ := pt E _ _
  map _ _ _ := map_pt _
  base _ _ _ := rfl
  act _ _ _ := (mv_pt _).symm
  σ _ _ _ := by rw [st_pt, mv_pt]

/-- The permutations of the last letters. -/
def ac (γ : Equiv.Perm (Fin q)) (φ : Family Y E q k) : Family Y E q k where
  f θ y := mv (blk (Equiv.refl _) γ) (φ.f θ y)
  map θ η y := by rw [map_mv, φ.map]
  base m _ θ := by rw [φ.base, mv_pt]
  act θ δ y := by
    rw [φ.act, mv_mv, mv_mv, blk_trans, blk_trans]
    rfl
  σ θ y t := by
    rw [φ.σ, st_mv, mv_mv, mv_mv, up_blk_trans_turn]
    congr 2
    exact (blk_refl _ 1).symm ▸ rfl

/-- The structure maps. -/
def str (φ : Family Y E q k) (t : (Δ[1] : SSet.{u}).obj k) : Family Y E (q + 1) k where
  f θ y := st (φ.f θ y) ((Δ[1] : SSet.{u}).map θ t)
  map θ η y := (map_st η _ _).trans (congrArg₂ st (φ.map θ η y)
    (Functor.map_comp_apply (Δ[1] : SSet.{u}) θ η t).symm)
  base m _ θ := (congrArg (fun z => st z _) (φ.base m θ)).trans (st_pt _)
  act θ δ y := (congrArg (fun z => st z _) (φ.act θ δ y)).trans ((st_mv _ _ _).trans
    (congrArg (fun e => mv e _) (blk_refl_add_one δ q).symm))
  σ θ y s := (congrArg (fun z => st z _) (φ.σ θ y s)).trans ((st_mv _ _ _).trans
    ((congrArg (mv _) (st_st _ _ _)).trans ((mv_mv _ _ _).trans
      (congrArg (fun e => mv e _) (swp_trans_up_turn _ q)))))

end Family

variable (Y E) in
/-- The spectrum of maps, simplex by simplex. -/
def homElements : Elements.{u} where
  X q :=
    { obj k := Family Y E q k
      map η := TypeCat.ofHom (Family.op η)
      map_id k := ConcreteCategory.hom_ext _ _ fun φ => Family.ext (by
        funext m k' θ y
        exact congrArg (fun η => φ.f η y) (Category.id_comp θ))
      map_comp η η' := ConcreteCategory.hom_ext _ _ fun φ => Family.ext (by
        funext m k' θ y
        exact congrArg (fun η => φ.f η y) (Category.assoc η η' θ)) }
  pt q k := Family.star Y E q k
  ac := Family.ac
  st := Family.str
  map_pt _ _ _ _ := rfl
  map_ac _ _ _ _ _ _ := rfl
  map_st q k k' η φ t := Family.ext (by
    funext m k'' θ y
    exact congrArg (st _) (Functor.map_comp_apply (Δ[1] : SSet.{u}) η θ t))
  ac_one q k φ := Family.ext (by
    funext m k' θ y
    exact (congrArg (fun e => mv e _) (blk_refl m q)).trans (mv_refl _))
  ac_mul q k γ δ φ := Family.ext (by
    funext m k' θ y
    refine Eq.trans ?_ (mv_mv (blk (Equiv.refl (Fin m)) δ) (blk (Equiv.refl (Fin m)) γ)
      (φ.f θ y)).symm
    rw [blk_trans]
    rfl)
  ac_pt q k γ := Family.ext (by
    funext m k' θ y
    exact mv_pt (X := E) (blk (Equiv.refl (Fin m)) γ))
  st_pt q k t := Family.ext (by
    funext m k' θ y
    exact st_pt _)
  st_boundary q k φ t ht := Family.ext (by
    funext m k' θ y
    exact st_boundary _ ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map θ ht))
  st_ac q k γ φ t := Family.ext (by
    funext m k' θ y
    exact (st_mv (blk (Equiv.refl (Fin m)) γ) (φ.f θ y) ((Δ[1] : SSet.{u}).map θ t)).trans
      (congrArg (fun e => mv e (st (φ.f θ y) ((Δ[1] : SSet.{u}).map θ t)))
        (blk_up (Equiv.refl (Fin m)) γ).symm))
  st_st q k φ s t := Family.ext (by
    funext m k' θ y
    exact (st_st _ _ _).trans (congrArg (fun e => mv e _) (blk_refl_swp m q).symm))

variable (Y E) in
/-- The symmetric spectrum of maps from `Y` to `E`. -/
def homSpectrum : SSet.SymmetricSpectrum.{u} :=
  (homElements Y E).spectrum

variable {q m : ℕ} {k k' : SimplexCategoryᵒᵖ}

/-- The value of a simplex of the spectrum of maps. -/
def val (φ : ((homSpectrum Y E).X q).obj k) (θ : k ⟶ k') (y : (Y.X m).obj k') :
    (E.X (m + q)).obj k' :=
  Family.f φ θ y

/-- Simplices with the same values are equal. -/
theorem val_ext {φ ψ : ((homSpectrum Y E).X q).obj k}
    (h : ∀ (m : ℕ) (k' : SimplexCategoryᵒᵖ) (θ : k ⟶ k') (y : (Y.X m).obj k'),
      val φ θ y = val ψ θ y) : φ = ψ :=
  Family.ext (by
    funext m k' θ y
    exact h m k' θ y)

/-- The values of a simplex under a simplicial operator. -/
theorem val_map (φ : ((homSpectrum Y E).X q).obj k) {k'' : SimplexCategoryᵒᵖ} (η : k ⟶ k')
    (θ : k' ⟶ k'') (y : (Y.X m).obj k'') :
    val (((homSpectrum Y E).X q).map η φ) θ y = val φ (η ≫ θ) y :=
  rfl

/-- The values of a simplex under a permutation. -/
theorem val_mv (φ : ((homSpectrum Y E).X q).obj k) (γ : Equiv.Perm (Fin q)) (θ : k ⟶ k')
    (y : (Y.X m).obj k') : val (mv γ φ) θ y = mv (blk (Equiv.refl (Fin m)) γ) (val φ θ y) :=
  rfl

/-- The values of a simplex under a structure map. -/
theorem val_st (φ : ((homSpectrum Y E).X q).obj k) (t : (Δ[1] : SSet.{u}).obj k) (θ : k ⟶ k')
    (y : (Y.X m).obj k') : val (st φ t) θ y = st (val φ θ y) ((Δ[1] : SSet.{u}).map θ t) :=
  rfl

/-- The values are natural. -/
theorem map_val (φ : ((homSpectrum Y E).X q).obj k) {k'' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (η : k' ⟶ k'') (y : (Y.X m).obj k') :
    (E.X (m + q)).map η (val φ θ y) = val φ (θ ≫ η) ((Y.X m).map η y) :=
  Family.map φ θ η y

/-- The value at a base point. -/
theorem val_base (φ : ((homSpectrum Y E).X q).obj k) (θ : k ⟶ k') :
    val φ θ (pt Y m k') = pt E (m + q) k' :=
  Family.base φ m θ

/-- The values are equivariant in the first letters. -/
theorem val_act (φ : ((homSpectrum Y E).X q).obj k) (θ : k ⟶ k') (δ : Equiv.Perm (Fin m))
    (y : (Y.X m).obj k') :
    val φ θ (mv δ y) = mv (blk δ (Equiv.refl (Fin q))) (val φ θ y) :=
  Family.act φ θ δ y

/-- The values are compatible with the structure maps. -/
theorem val_σ (φ : ((homSpectrum Y E).X q).obj k) (θ : k ⟶ k') (y : (Y.X m).obj k')
    (t : (Δ[1] : SSet.{u}).obj k') : val φ θ (st y t) = mv (turn m q) (st (val φ θ y) t) :=
  Family.σ φ θ y t

/-- A map into a level of the spectrum of maps, from its values. -/
def mapOf {L : SSet.{u}} (f : ∀ (m : ℕ) (k : SimplexCategoryᵒᵖ), (Y.X m).obj k → L.obj k →
      (E.X (m + q)).obj k)
    (map : ∀ m k k' (θ : k ⟶ k') y l, (E.X (m + q)).map θ (f m k y l) =
      f m k' ((Y.X m).map θ y) (L.map θ l))
    (base : ∀ m k l, f m k (pt Y m k) l = pt E (m + q) k)
    (act : ∀ m k (δ : Equiv.Perm (Fin m)) y l,
      f m k (mv δ y) l = mv (blk δ (Equiv.refl (Fin q))) (f m k y l))
    (σ : ∀ m k y l t, f (m + 1) k (st y t) l = mv (turn m q) (st (f m k y l) t)) :
    L ⟶ (homSpectrum Y E).X q where
  app k := TypeCat.ofHom fun l => Family.mk (fun {m k'} θ y => f m k' y (L.map θ l))
    (fun θ η y => (map _ _ _ η y _).trans (congrArg (f _ _ _)
      (Functor.map_comp_apply L θ η l).symm))
    (fun m _ θ => base m _ _) (fun θ δ y => act _ _ δ y _) (fun θ y t => σ _ _ y _ t)
  naturality k k' η := ConcreteCategory.hom_ext _ _ fun l => Family.ext (by
    funext m k'' θ y
    exact congrArg (f m k'' y) (Functor.map_comp_apply L η θ l).symm)

/-- Restriction of maps along a morphism. -/
def homRestrict (i : X ⟶ Y) (E : SSet.SymmetricSpectrum.{u}) : homSpectrum Y E ⟶ homSpectrum X E :=
  homOf (fun _ _ φ => Family.mk (fun {m k'} θ x => val φ θ ((Hom.app i m).app k' x))
      (fun θ η x => (map_val φ θ η _).trans (congrArg (val φ _) (map_app (Hom.app i _) η x)))
      (fun m k' θ => (congrArg (val φ θ) (hom_pt i m k')).trans (val_base φ θ))
      (fun θ δ x => (congrArg (val φ θ) (hom_mv i δ x)).trans (val_act φ θ δ _))
      (fun θ x t => (congrArg (val φ θ) (hom_st i x t)).trans (val_σ φ θ _ t)))
    (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)

/-- Composition of maps with a morphism. -/
def homCompose (Y : SSet.SymmetricSpectrum.{u}) (p : E ⟶ E') : homSpectrum Y E ⟶ homSpectrum Y E' :=
  homOf (fun q _ φ => Family.mk (fun {m k'} θ y => (Hom.app p (m + q)).app k' (val φ θ y))
      (fun θ η y => (map_app (Hom.app p _) η _).trans (congrArg _ (map_val φ θ η y)))
      (fun _ k' θ => (congrArg _ (val_base φ θ)).trans (hom_pt p _ k'))
      (fun θ δ y => (congrArg _ (val_act φ θ δ y)).trans (hom_mv p _ _))
      (fun θ y t => (congrArg _ (val_σ φ θ y t)).trans ((hom_mv p _ _).trans
        (congrArg _ (hom_st p _ t)))))
    (fun _ _ _ _ _ => rfl)
    (fun _ _ => val_ext fun _ _ _ _ => hom_pt p _ _)
    (fun _ _ γ φ => val_ext fun m _ θ y => hom_mv p (blk (Equiv.refl (Fin m)) γ) (val φ θ y))
    (fun _ _ φ t => val_ext fun _ _ θ y => hom_st p (val φ θ y) ((Δ[1] : SSet.{u}).map θ t))

end ComplementaryLemmas.SymmetricSmash

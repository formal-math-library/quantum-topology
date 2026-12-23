import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Cotensor

/-!
# Exchange of the two kinds of maps into a symmetric spectrum

The spectrum of maps from a symmetric spectrum `A` to the spectrum of maps from a simplicial set `L`
to `E` is that of maps from `L` to the spectrum of maps from `A` to `E`.

## Main definitions

* `ComplementaryLemmas.SymmetricSmash.exchange`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open SSet.SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas.SymmetricSmash

/-! ### Three blocks of letters -/

/-- Three blocks of letters, with the brackets moved. -/
abbrev asc (m n q : ℕ) : Fin (m + n + q) ≃ Fin (m + (n + q)) :=
  finCongr (Nat.add_assoc m n q)

/-- Block sums are associative. -/
theorem blk_trans_asc {m m' n n' q q' : ℕ} (δ : Fin m ≃ Fin m') (γ : Fin n ≃ Fin n')
    (ε : Fin q ≃ Fin q') :
    (blk (blk δ γ) ε).trans (asc m' n' q') = (asc m n q).trans (blk δ (blk γ ε)) :=
  equiv_ext fun i => by
    have := i.isLt
    simp only [Equiv.trans_apply, blk_coe, finCongr_apply, Fin.val_cast]
    split_ifs <;> first | omega | simp only [Nat.sub_sub, Nat.add_assoc]

/-- A letter that moves over two blocks, and then stands in the first one. -/
theorem turn_trans_blk_turn (m n q : ℕ) :
    ((turn (m + n) q).trans (blk (turn m n) (Equiv.refl (Fin q)))).trans (asc (m + 1) n q) =
      (up (asc m n q)).trans (turn m (n + q)) :=
  equiv_ext fun i => by
    have := i.isLt
    simp only [Equiv.trans_apply, blk_coe, finCongr_apply, Fin.val_cast, turn_coe, Equiv.refl_apply]
    split_ifs <;> omega

/-- A letter that moves over the last of three blocks. -/
theorem turn_trans_asc (m n q : ℕ) :
    (turn (m + n) q).trans (asc m (n + 1) q) =
      (up (asc m n q)).trans (@blk m m (n + q + 1) (n + 1 + q) (Equiv.refl (Fin m)) (turn n q)) :=
  equiv_ext fun i => by
    have := i.isLt
    refine Eq.trans ?_ (blk_coe (Equiv.refl (Fin m)) (turn n q) (up (asc m n q) i)).symm
    simp only [Equiv.trans_apply, blk_coe, finCongr_apply, Fin.val_cast, turn_coe, Equiv.refl_apply]
    split_ifs <;> omega

variable {A X Y E : SSet.SymmetricSpectrum.{u}} {m n q : ℕ} {L : SSet.{u}} {K : L.Subcomplex}
  {k k' : SimplexCategoryᵒᵖ}

/-- The values of a simplex of the spectrum of maps under a bijection. -/
theorem val_move {q' : ℕ} (φ : ((homSpectrum A E).X q).obj k) (e : Fin q ≃ Fin q') (θ : k ⟶ k')
    (a : (A.X m).obj k') : val (mv e φ) θ a = mv (blk (Equiv.refl (Fin m)) e) (val φ θ a) := by
  obtain rfl : q = q' := Fin.equiv_iff_eq.1 ⟨e⟩
  rfl

/-! ### The exchange -/

/-- The value of an exchanged simplex. -/
def exchangeVal (φ : ((homSpectrum A (cotensor q K E)).X n).obj k) (θ : k ⟶ k') (a : (A.X m).obj k')
    (l : L.obj k') : (E.X (m + (n + q))).obj k' :=
  mv (asc m n q) (coval (val φ θ a) (𝟙 k') l)

/-- The values of an exchanged simplex are natural. -/
theorem map_exchangeVal (φ : ((homSpectrum A (cotensor q K E)).X n).obj k) {k'' : SimplexCategoryᵒᵖ}
    (θ : k ⟶ k') (η : k' ⟶ k'') (a : (A.X m).obj k') (l : L.obj k') :
    (E.X (m + (n + q))).map η (exchangeVal φ θ a l) =
      exchangeVal φ (θ ≫ η) ((A.X m).map η a) (L.map η l) :=
  (map_mv _ η _).trans (congrArg (mv (asc m n q)) ((map_coval _ η l).trans
    (congrArg (fun z => coval z (𝟙 k'') (L.map η l)) (map_val φ θ η a))))

/-- The simplex of the spectrum of maps for a simplex of `L`. -/
def exchangeFamily (φ : ((homSpectrum A (cotensor q K E)).X n).obj k) (θ : k ⟶ k') (l : L.obj k') :
    Family A E (n + q) k' where
  f η a := exchangeVal φ (θ ≫ η) a (L.map η l)
  map η η' a := (map_exchangeVal φ _ η' a _).trans (congrArg₂ (fun η l => exchangeVal φ η _ l)
    (Category.assoc θ η η') (Functor.map_comp_apply L η η' l).symm)
  base m k'' η := (congrArg (fun z => mv (asc m n q) (coval z (𝟙 k'') _)) (val_base φ _)).trans
    (mv_pt _)
  act {m k''} η δ a := by
    refine (congrArg (fun z => mv (asc m n q) (coval z (𝟙 k'') (L.map η l)))
      (val_act φ (θ ≫ η) δ a)).trans ?_
    rw [coval_mv, mv_mv, blk_trans_asc, blk_refl, ← mv_mv]
    rfl
  σ {m k''} η a t := by
    refine (congrArg (fun z => mv (asc (m + 1) n q) (coval z (𝟙 k'') (L.map η l)))
      (val_σ φ (θ ≫ η) a t)).trans ?_
    rw [coval_mv, coval_st, mv_mv, mv_mv, ← Equiv.trans_assoc, turn_trans_blk_turn, ← mv_mv,
      ← st_mv]
    rfl

/-- The exchanged simplex. -/
def exchangeCofamily (φ : ((homSpectrum A (cotensor q K E)).X n).obj k) :
    Cofamily q K (homSpectrum A E) n k where
  f θ l := exchangeFamily φ θ l
  map θ η l := val_ext fun _ _ η' a => congrArg₂ (fun η l => exchangeVal φ η a l)
    (Category.assoc θ η η').symm (Functor.map_comp_apply L η η' l)
  zero _ _ hl := val_ext fun m _ η _ =>
    (congrArg (mv (asc m n q)) (coval_zero _ _ (K.map η hl))).trans (mv_pt _)

/-- Simplices of the spectrum of maps from `L` to a spectrum of maps with the same values are
equal. -/
theorem coval_val_ext {φ ψ : ((cotensor q K (homSpectrum A E)).X n).obj k}
    (h : ∀ (k' k'' : SimplexCategoryᵒᵖ) (θ : k ⟶ k') (η : k' ⟶ k'') (m : ℕ) (l : L.obj k')
      (a : (A.X m).obj k''), val (coval φ θ l) η a = val (coval ψ θ l) η a) : φ = ψ :=
  coval_ext fun k' θ l => val_ext fun m k'' η a => h k' k'' θ η m l a

variable (A K E) in
/-- The exchange of the two kinds of maps. -/
def exchange (q : ℕ) : homSpectrum A (cotensor q K E) ⟶ cotensor q K (homSpectrum A E) :=
  homOf (fun _ _ φ => exchangeCofamily φ)
    (fun n k k' η φ => coval_val_ext fun k₁ k₂ θ η' m l a =>
      congrArg (fun θ => exchangeVal φ θ a (L.map η' l)) (Category.assoc η θ η'))
    (fun n k => coval_val_ext fun k₁ k₂ θ η m l a => mv_pt (asc m n q))
    (fun n k γ φ => coval_val_ext fun k₁ k₂ θ η m l a => by
      refine (congrArg (fun z => mv (asc m n q) (coval z (𝟙 k₂) (L.map η l)))
        (val_mv φ γ (θ ≫ η) a)).trans ?_
      rw [coval_mv, mv_mv, blk_trans_asc, ← mv_mv]
      rfl)
    (fun n k φ t => coval_val_ext fun k₁ k₂ θ η m l a => by
      refine (congrArg (fun z => mv (asc m (n + 1) q) (coval z (𝟙 k₂) (L.map η l)))
        (val_st φ t (θ ≫ η) a)).trans ?_
      rw [coval_st, mv_mv, turn_trans_asc, ← mv_mv, ← st_mv]
      refine Eq.trans ?_ (val_move (st (exchangeFamily φ θ l) ((Δ[1] : SSet.{u}).map θ t))
        (turn n q) η a).symm
      exact congrArg (fun s => mv (@blk m m (n + q + 1) (n + 1 + q) (Equiv.refl (Fin m)) (turn n q))
        (st (exchangeVal φ (θ ≫ η) a (L.map η l)) s))
          (Functor.map_comp_apply (Δ[1] : SSet.{u}) θ η t))

/-- Bijections in a commuting square, on simplices. -/
theorem mv_symm_comm {a b a' b' : ℕ} {e : Fin a ≃ Fin b} {e' : Fin a' ≃ Fin b'} {c : Fin a ≃ Fin a'}
    {d : Fin b ≃ Fin b'} (h : c.trans e' = e.trans d) (x : (E.X b).obj k) :
    mv e'.symm (mv d x) = mv c (mv e.symm x) := by
  have h' : mv d x = mv e' (mv c (mv e.symm x)) := by
    rw [mv_mv, h, ← mv_mv, mv_mv_symm]
  rw [h', mv_symm_mv]

/-- The value of a simplex exchanged back. -/
def exchangeBackVal (ψ : ((cotensor q K (homSpectrum A E)).X n).obj k) (θ : k ⟶ k')
    (a : (A.X m).obj k') (l : L.obj k') : (E.X (m + n + q)).obj k' :=
  mv (asc m n q).symm (val (coval ψ θ l) (𝟙 k') a)

/-- The values of a simplex exchanged back are natural. -/
theorem map_exchangeBackVal (ψ : ((cotensor q K (homSpectrum A E)).X n).obj k)
    {k'' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (η : k' ⟶ k'') (a : (A.X m).obj k') (l : L.obj k') :
    (E.X (m + n + q)).map η (exchangeBackVal ψ θ a l) =
      exchangeBackVal ψ (θ ≫ η) ((A.X m).map η a) (L.map η l) := by
  refine (map_mv _ η _).trans (congrArg (mv (asc m n q).symm) ?_)
  refine (map_val (coval ψ θ l) (𝟙 k') η a).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => val z (𝟙 k'') ((A.X m).map η a)) (Cofamily.map ψ θ η l))
  refine Eq.trans ?_ (val_map (coval ψ θ l) η (𝟙 k'') ((A.X m).map η a)).symm
  rw [Category.id_comp, Category.comp_id]

/-- The simplex of the spectrum of maps from `L` for a simplex of `A`. -/
def exchangeBackCofamily (ψ : ((cotensor q K (homSpectrum A E)).X n).obj k) (θ : k ⟶ k')
    (a : (A.X m).obj k') : Cofamily q K E (m + n) k' where
  f η l := exchangeBackVal ψ (θ ≫ η) ((A.X m).map η a) l
  map η η' l := (map_exchangeBackVal ψ _ η' _ l).trans
    (congrArg₂ (fun η a => exchangeBackVal ψ η a _) (Category.assoc θ η η')
      (Functor.map_comp_apply (A.X m) η η' a).symm)
  zero _ _ hl := (congrArg (fun z => mv (asc m n q).symm (val z (𝟙 _) _))
    (coval_zero ψ _ hl)).trans (mv_pt _)

/-- The simplex exchanged back. -/
def exchangeBackFamily (ψ : ((cotensor q K (homSpectrum A E)).X n).obj k) :
    Family A (cotensor q K E) n k where
  f θ a := exchangeBackCofamily ψ θ a
  map θ η a := coval_ext fun k'' η' l => congrArg₂ (fun η a => exchangeBackVal ψ η a l)
    (Category.assoc θ η η').symm (Functor.map_comp_apply (A.X _) η η' a)
  base m k' θ := coval_ext fun k'' η l => by
    refine (congrArg (fun a => exchangeBackVal ψ (θ ≫ η) a l) (map_pt η)).trans ?_
    exact (congrArg (mv (asc m n q).symm) (val_base _ _)).trans (mv_pt _)
  act {m k'} θ δ a := coval_ext fun k'' η l => by
    refine (congrArg (fun a => exchangeBackVal ψ (θ ≫ η) a l) (map_mv δ η a)).trans ?_
    refine (congrArg (mv (asc m n q).symm) (val_act _ _ δ _)).trans ?_
    refine Eq.trans ?_ (coval_mv (exchangeBackCofamily ψ θ a) (blk δ (Equiv.refl (Fin n))) η l).symm
    exact mv_symm_comm ((blk_trans_asc δ (Equiv.refl (Fin n)) (Equiv.refl (Fin q))).trans
      (congrArg (fun e => (asc m n q).trans (blk δ e)) (blk_refl n q))) _
  σ {m k'} θ a t := coval_ext fun k'' η l => by
    refine (congrArg (fun a => exchangeBackVal ψ (θ ≫ η) a l) (map_st η a t)).trans ?_
    refine (congrArg (mv (asc (m + 1) n q).symm) (val_σ _ _ _ _)).trans ?_
    refine Eq.trans ?_ (coval_mv (st (exchangeBackCofamily ψ θ a) t) (turn m n) η l).symm
    refine (mv_symm_comm (turn_trans_blk_turn m n q) _).trans ?_
    rw [← up_symm, ← st_mv, ← mv_mv]
    rfl

/-- A morphism of symmetric spectra that is bijective on simplices is an isomorphism. -/
def isoOf (f : X ⟶ Y) (g : ∀ n k, (Y.X n).obj k → (X.X n).obj k)
    (h₁ : ∀ n k x, g n k ((Hom.app f n).app k x) = x)
    (h₂ : ∀ n k y, (Hom.app f n).app k (g n k y) = y) : X ≅ Y where
  hom := f
  inv := homOf g
    (fun n k k' θ y => (h₁ n k' _).symm.trans (congrArg (g n k')
      ((map_app (Hom.app f n) θ _).symm.trans (congrArg ((Y.X n).map θ) (h₂ n k y)))))
    (fun n k => (congrArg (g n k) (hom_pt f n k).symm).trans (h₁ n k _))
    (fun n k γ y => (congrArg (fun z => g n k (mv γ z)) (h₂ n k y).symm).trans
      ((congrArg (g n k) (hom_mv f γ _).symm).trans (h₁ n k _)))
    (fun n k y t => (congrArg (fun z => g (n + 1) k (st z t)) (h₂ n k y).symm).trans
      ((congrArg (g (n + 1) k) (hom_st f _ t).symm).trans (h₁ (n + 1) k _)))
  hom_inv_id := hom_ext_app h₁
  inv_hom_id := hom_ext_app h₂

/-- Exchanging back and forth. -/
theorem exchangeBackFamily_exchangeCofamily (φ : ((homSpectrum A (cotensor q K E)).X n).obj k) :
    exchangeBackFamily (q := q) (K := K) (E := E) (exchangeCofamily φ) = φ :=
  val_ext fun m k' θ a => coval_ext fun k'' η l => by
    have h : coval (val φ ((θ ≫ η) ≫ 𝟙 k'') ((A.X m).map η a)) (𝟙 k'') (L.map (𝟙 k'') l) =
        coval (val φ θ a) η l := by
      refine (congrArg₂ (fun θ l => coval (val φ θ ((A.X m).map η a)) (𝟙 k'') l)
        (Category.comp_id _) (Functor.map_id_apply L k'' l)).trans ?_
      refine (congrArg (fun z => coval z (𝟙 k'') l) (map_val φ θ η a).symm).trans ?_
      exact congrArg (fun η => coval (val φ θ a) η l) (Category.comp_id η)
    exact (mv_symm_mv _ _).trans h

/-- Exchanging forth and back. -/
theorem exchangeCofamily_exchangeBackFamily (ψ : ((cotensor q K (homSpectrum A E)).X n).obj k) :
    exchangeCofamily (exchangeBackFamily ψ) = ψ :=
  coval_val_ext fun k' k'' θ η m l a => by
    have h : val (coval ψ ((θ ≫ η) ≫ 𝟙 k'') (L.map η l)) (𝟙 k'') ((A.X m).map (𝟙 k'') a) =
        val (coval ψ θ l) η a := by
      refine (congrArg₂ (fun θ a => val (coval ψ θ (L.map η l)) (𝟙 k'') a)
        (Category.comp_id _) (Functor.map_id_apply (A.X m) k'' a)).trans ?_
      refine (congrArg (fun z => val z (𝟙 k'') a) (Cofamily.map ψ θ η l).symm).trans ?_
      exact congrArg (fun η => val (coval ψ θ l) η a) (Category.comp_id η)
    exact (mv_mv_symm _ _).trans h

variable (A K E) in
/-- The exchange of the two kinds of maps is an isomorphism. -/
def exchangeIso (q : ℕ) : homSpectrum A (cotensor q K E) ≅ cotensor q K (homSpectrum A E) :=
  isoOf (exchange A E K q) (fun _ _ ψ => exchangeBackFamily ψ)
    (fun _ _ φ => exchangeBackFamily_exchangeCofamily φ)
    (fun _ _ ψ => exchangeCofamily_exchangeBackFamily ψ)

end ComplementaryLemmas.SymmetricSmash

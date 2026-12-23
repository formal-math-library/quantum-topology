import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Extension

/-!
# Maps from a simplicial set into a symmetric spectrum

For a subobject `K` of a simplicial set `L`, the maps from `L` to the levels `n + q` of a symmetric
spectrum `E` that take `K` to the base point form a symmetric spectrum. It is injective if `E` is.
For `q = 0` and the interval these are the paths in `E`, for `q = 1` and the interval with its
boundary the loops in the shift of `E`.

## Main definitions

* `ComplementaryLemmas.SymmetricSmash.cotensor`

## Main statements

* `ComplementaryLemmas.SymmetricSmash.isInjective_cotensor`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open SSet.SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas.SymmetricSmash

variable {q : ℕ} {L : SSet.{u}} {K : L.Subcomplex} {X Y E : SSet.SymmetricSpectrum.{u}}

variable (q K E) in
/-- A simplex of level `n` of the spectrum of maps from `L` to the levels `n + q` of `E`. -/
@[ext]
structure Cofamily (n : ℕ) (k : SimplexCategoryᵒᵖ) where
  /-- The values, for each simplicial operator. -/
  f : ∀ {k'}, (k ⟶ k') → L.obj k' → (E.X (n + q)).obj k'
  /-- The values are natural. -/
  map : ∀ {k' k''} (θ : k ⟶ k') (η : k' ⟶ k'') (l : L.obj k'),
    (E.X (n + q)).map η (f θ l) = f (θ ≫ η) (L.map η l)
  /-- The values on the subobject are base points. -/
  zero : ∀ {k'} (θ : k ⟶ k') (l : L.obj k'), l ∈ K.obj k' → f θ l = pt E (n + q) k'

namespace Cofamily

variable {n : ℕ} {k k' : SimplexCategoryᵒᵖ}

/-- The simplicial operators. -/
def op (η : k ⟶ k') (φ : Cofamily q K E n k) : Cofamily q K E n k' where
  f θ l := φ.f (η ≫ θ) l
  map θ θ' l := by rw [φ.map, Category.assoc]
  zero θ := φ.zero _

variable (q K E n k) in
/-- The base point. -/
def star : Cofamily q K E n k where
  f _ _ := pt E _ _
  map _ _ _ := map_pt _
  zero _ _ _ := rfl

/-- The permutations. -/
def ac (γ : Equiv.Perm (Fin n)) (φ : Cofamily q K E n k) : Cofamily q K E n k where
  f θ l := mv (blk γ (Equiv.refl (Fin q))) (φ.f θ l)
  map θ η l := by rw [map_mv, φ.map]
  zero θ l hl := by rw [φ.zero θ l hl, mv_pt]

/-- The structure maps. -/
def str (φ : Cofamily q K E n k) (t : (Δ[1] : SSet.{u}).obj k) : Cofamily q K E (n + 1) k where
  f θ l := mv (turn n q) (st (φ.f θ l) ((Δ[1] : SSet.{u}).map θ t))
  map θ η l := (map_mv _ η _).trans (congrArg (mv (turn n q)) ((map_st η _ _).trans
    (congrArg₂ st (φ.map θ η l) (Functor.map_comp_apply (Δ[1] : SSet.{u}) θ η t).symm)))
  zero θ l hl := (congrArg (fun z => mv (turn n q) (st z _)) (φ.zero θ l hl)).trans
    ((congrArg _ (st_pt _)).trans (mv_pt _))

end Cofamily

variable (q K E) in
/-- The spectrum of maps from `L`, simplex by simplex. -/
def cotensorElements : Elements.{u} where
  X n :=
    { obj k := Cofamily q K E n k
      map η := TypeCat.ofHom (Cofamily.op η)
      map_id k := ConcreteCategory.hom_ext _ _ fun φ => Cofamily.ext (by
        funext k' θ l
        exact congrArg (fun η => φ.f η l) (Category.id_comp θ))
      map_comp η η' := ConcreteCategory.hom_ext _ _ fun φ => Cofamily.ext (by
        funext k' θ l
        exact congrArg (fun η => φ.f η l) (Category.assoc η η' θ)) }
  pt n k := Cofamily.star q K E n k
  ac := Cofamily.ac
  st := Cofamily.str
  map_pt _ _ _ _ := rfl
  map_ac _ _ _ _ _ _ := rfl
  map_st n k k' η φ t := Cofamily.ext (by
    funext k'' θ l
    exact congrArg (fun s => mv (turn n q) (st _ s))
      (Functor.map_comp_apply (Δ[1] : SSet.{u}) η θ t))
  ac_one n k φ := Cofamily.ext (by
    funext k' θ l
    exact (congrArg (fun e => mv e _) (blk_refl n q)).trans (mv_refl _))
  ac_mul n k γ δ φ := Cofamily.ext (by
    funext k' θ l
    refine Eq.trans ?_ (mv_mv (blk δ (Equiv.refl (Fin q))) (blk γ (Equiv.refl (Fin q)))
      (φ.f θ l)).symm
    rw [blk_trans]
    rfl)
  ac_pt n k γ := Cofamily.ext (by
    funext k' θ l
    exact mv_pt (X := E) (blk γ (Equiv.refl (Fin q))))
  st_pt n k t := Cofamily.ext (by
    funext k' θ l
    exact (congrArg (mv (turn n q)) (st_pt _)).trans (mv_pt _))
  st_boundary n k φ t ht := Cofamily.ext (by
    funext k' θ l
    exact (congrArg (mv (turn n q)) (st_boundary _
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map θ ht))).trans (mv_pt _))
  st_ac n k γ φ t := Cofamily.ext (by
    funext k' θ l
    let z := st (φ.f θ l) ((Δ[1] : SSet.{u}).map θ t)
    refine (congrArg (mv (turn n q)) (st_mv (blk γ (Equiv.refl (Fin q))) (φ.f θ l) _)).trans ?_
    refine (mv_mv (up (blk γ (Equiv.refl (Fin q)))) (turn n q) z).trans
      (Eq.trans ?_ (mv_mv (turn n q) (blk (up γ) (Equiv.refl (Fin q))) z).symm)
    exact congrArg (fun e => mv e z) (up_blk_trans_turn γ (Equiv.refl (Fin q))))
  st_st n k φ s t := Cofamily.ext (by
    funext k' θ l
    let s' := (Δ[1] : SSet.{u}).map θ s
    let t' := (Δ[1] : SSet.{u}).map θ t
    have h (s t : (Δ[1] : SSet.{u}).obj k') :
        mv (turn (n + 1) q) (st (mv (turn n q) (st (φ.f θ l) s)) t) =
          mv ((up (turn n q)).trans (turn (n + 1) q)) (st (st (φ.f θ l) s) t) := by
      rw [st_mv, mv_mv]
    refine (h s' t').trans (Eq.trans ?_
      (congrArg (mv (blk (swp n) (Equiv.refl (Fin q)))) (h t' s')).symm)
    rw [st_st, mv_mv, mv_mv, up_turn_trans_turn])

variable (q K E) in
/-- The symmetric spectrum of maps from `L` to the levels `n + q` of `E` that take `K` to the base
point. -/
def cotensor : SSet.SymmetricSpectrum.{u} :=
  (cotensorElements q K E).spectrum

variable {n : ℕ} {k k' : SimplexCategoryᵒᵖ}

/-- The value of a simplex of the spectrum of maps from `L`. -/
def coval (φ : ((cotensor q K E).X n).obj k) (θ : k ⟶ k') (l : L.obj k') : (E.X (n + q)).obj k' :=
  Cofamily.f φ θ l

/-- Simplices with the same values are equal. -/
theorem coval_ext {φ ψ : ((cotensor q K E).X n).obj k}
    (h : ∀ (k' : SimplexCategoryᵒᵖ) (θ : k ⟶ k') (l : L.obj k'), coval φ θ l = coval ψ θ l) :
    φ = ψ :=
  Cofamily.ext (by
    funext k' θ l
    exact h k' θ l)

/-- The values are natural. -/
theorem map_coval (φ : ((cotensor q K E).X n).obj k) (θ : k ⟶ k') (l : L.obj k) :
    (E.X (n + q)).map θ (coval φ (𝟙 k) l) =
      coval (((cotensor q K E).X n).map θ φ) (𝟙 k') (L.map θ l) :=
  (Cofamily.map φ (𝟙 k) θ l).trans (congrArg (fun η => Cofamily.f φ η (L.map θ l))
    ((Category.id_comp θ).trans (Category.comp_id θ).symm))

/-- The values on the subobject. -/
theorem coval_zero (φ : ((cotensor q K E).X n).obj k) (θ : k ⟶ k') {l : L.obj k'}
    (hl : l ∈ K.obj k') : coval φ θ l = pt E (n + q) k' :=
  Cofamily.zero φ θ l hl

/-- The values of a simplex under a bijection. -/
theorem coval_mv {n' : ℕ} (φ : ((cotensor q K E).X n).obj k) (e : Fin n ≃ Fin n') (θ : k ⟶ k')
    (l : L.obj k') : coval (mv e φ) θ l = mv (blk e (Equiv.refl (Fin q))) (coval φ θ l) := by
  obtain rfl : n = n' := Fin.equiv_iff_eq.1 ⟨e⟩
  rfl

/-- The values of a simplex under a structure map. -/
theorem coval_st (φ : ((cotensor q K E).X n).obj k) (t : (Δ[1] : SSet.{u}).obj k) (l : L.obj k) :
    coval (st φ t) (𝟙 k) l = mv (turn n q) (st (coval φ (𝟙 k) l) t) :=
  congrArg (fun s => mv (turn n q) (st (coval φ (𝟙 k) l) s))
    (Functor.map_id_apply (Δ[1] : SSet.{u}) k t)

/-- A map into the spectrum of maps from `L`, as a map from `L` into the spectrum of maps. -/
def ofCotensor (f : X ⟶ cotensor q K E) : L ⟶ (homSpectrum X E).X q :=
  mapOf (fun n k x l => coval ((Hom.app f n).app k x) (𝟙 k) l)
    (fun n _ k' θ x l => (map_coval _ θ l).trans
      (congrArg (fun φ => coval φ (𝟙 k') (L.map θ l)) (map_app (Hom.app f n) θ x)))
    (fun n k l => congrArg (fun φ => coval φ (𝟙 k) l) (hom_pt f n k))
    (fun _ k γ x l => congrArg (fun φ => coval φ (𝟙 k) l) (hom_mv f γ x))
    (fun _ k x l t => (congrArg (fun φ => coval φ (𝟙 k) l) (hom_st f x t)).trans (coval_st _ t l))

/-- The values of a map from `L` into the spectrum of maps. -/
theorem eval_ofCotensor (f : X ⟶ cotensor q K E) (x : (X.X n).obj k) (l : L.obj k) :
    eval (ofCotensor f) x l = coval ((Hom.app f n).app k x) (𝟙 k) l :=
  congrArg (coval ((Hom.app f n).app k x) (𝟙 k)) (Functor.map_id_apply L k l)

/-- Maps into the spectrum of maps from `L` with the same values are equal. -/
theorem hom_coval_ext {f g : X ⟶ cotensor q K E}
    (h : ∀ (n : ℕ) k (x : (X.X n).obj k) (l : L.obj k),
      coval ((Hom.app f n).app k x) (𝟙 k) l = coval ((Hom.app g n).app k x) (𝟙 k) l) : f = g := by
  have e (f : X ⟶ cotensor q K E) {n : ℕ} {k k' : SimplexCategoryᵒᵖ} (x : (X.X n).obj k)
      (θ : k ⟶ k') (l : L.obj k') : coval ((Hom.app f n).app k x) θ l =
        coval ((Hom.app f n).app k' ((X.X n).map θ x)) (𝟙 k') l := by
    refine Eq.trans ?_ (congrArg (fun φ => coval φ (𝟙 k') l) (map_app (Hom.app f n) θ x))
    exact congrArg (fun η => coval ((Hom.app f n).app k x) η l) (Category.comp_id θ).symm
  exact hom_ext_app fun n k x => coval_ext fun k' θ l =>
    (e f x θ l).trans ((h n k' _ l).trans (e g x θ l).symm)

/-- A map from `L` into the spectrum of maps that takes `K` to the base point, as a map into the
spectrum of maps from `L`. -/
def toCotensor (g : L ⟶ (homSpectrum X E).X q)
    (hg : ∀ k (l : L.obj k), l ∈ K.obj k → g.app k l = pt (homSpectrum X E) q k) :
    X ⟶ cotensor q K E :=
  homOf (fun n _ x => Cofamily.mk (fun θ l => eval g ((X.X n).map θ x) l)
      (fun θ η l => (map_eval g η _ l).trans
        (congrArg (fun z => eval g z _) (Functor.map_comp_apply (X.X n) θ η x).symm))
      (fun θ l hl => congrArg (fun φ => val φ (𝟙 _) ((X.X n).map θ x)) (hg _ l hl)))
    (fun n _ _ η x => coval_ext fun _ θ l =>
      congrArg (fun z => eval g z l) (Functor.map_comp_apply (X.X n) η θ x))
    (fun _ _ => coval_ext fun _ θ l =>
      (congrArg (fun z => eval g z l) (map_pt θ)).trans (eval_pt g l))
    (fun _ _ γ x => coval_ext fun _ θ l =>
      (congrArg (fun z => eval g z l) (map_mv γ θ x)).trans (val_act _ _ γ _))
    (fun _ _ x t => coval_ext fun _ θ l =>
      (congrArg (fun z => eval g z l) (map_st θ x t)).trans (eval_st g _ l _))

/-- The values of a map into the spectrum of maps from `L`. -/
theorem coval_toCotensor (g : L ⟶ (homSpectrum X E).X q)
    (hg : ∀ k (l : L.obj k), l ∈ K.obj k → g.app k l = pt (homSpectrum X E) q k)
    (x : (X.X n).obj k) (l : L.obj k) :
    coval ((Hom.app (toCotensor g hg) n).app k x) (𝟙 k) l = eval g x l :=
  congrArg (fun z => eval g z l) (Functor.map_id_apply (X.X n) k x)

/-- The spectrum of maps from a simplicial set to an injective symmetric spectrum is injective. -/
theorem isInjective_cotensor (hE : IsInjective E) : IsInjective (cotensor q K E) := by
  intro A B i hi hi' g
  have e : K.ι ≫ ofCotensor g = toUnit _ ≫ (homSpectrum A E).base q :=
    eval_ext fun m k a l => (eval_ofCotensor g a l.1).trans
      (Cofamily.zero ((Hom.app g m).app k a) (𝟙 k) l.1 l.2)
  obtain ⟨l, h₁, h₂⟩ := exists_extension_of_mono (i := i) (j := K.ι)
    (f := toUnit _ ≫ (homSpectrum B E).base q) (g := ofCotensor g) hE hi (fun m => by
      have := hi m
      exact isWeakEquivalence_unionProd_left _ (hi' m) _) (by
      rw [e]
      rfl)
  have hl (k : SimplexCategoryᵒᵖ) (x : L.obj k) (hx : x ∈ K.obj k) :
      l.app k x = pt (homSpectrum B E) q k := app_eq h₁ k ⟨x, hx⟩
  refine ⟨toCotensor l hl, hom_coval_ext fun n k a x => ?_⟩
  refine (coval_toCotensor l hl ((Hom.app i n).app k a) x).trans ?_
  exact (congrArg (fun f => eval f a x) h₂).trans (eval_ofCotensor g a x)

end ComplementaryLemmas.SymmetricSmash

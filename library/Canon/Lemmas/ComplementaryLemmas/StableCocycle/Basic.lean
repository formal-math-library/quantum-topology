/-
The stable rational cocycles of a symmetric spectrum and the spectrum that represents them.
-/
import Canon.Lemmas.ComplementaryLemmas.StableCocycle.Exchange
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Free
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Functor

/-!
# Stable cocycles of a symmetric spectrum

A stable cocycle of a symmetric spectrum `A` consists of cocycles of degree `n` of the levels `n` of
`A` that vanish on the base points, change with the signs of the permutations and are compatible
with integration along the structure maps. Stable cocycles are represented by a symmetric spectrum,
whose simplices are the stable cocycles of the free symmetric spectra on simplices.

## Main definitions

* `ComplementaryLemmas.StableCocycle.cocycles`: the stable cocycles.
* `ComplementaryLemmas.StableCocycle.space`: the representing spectrum.
* `ComplementaryLemmas.StableCocycle.univ`: the universal stable cocycle.
* `ComplementaryLemmas.StableCocycle.classify`: the morphism that classifies a stable cocycle.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open SSet.SymmetricSpectrum ComplementaryLemmas.SymmetricSmash

noncomputable section

namespace ComplementaryLemmas.StableCocycle

variable (V : Type u) [AddCommGroup V] (A B : SSet.SymmetricSpectrum.{u})

/-! ### Simplices of a spectrum as morphisms -/

section Point

variable {A B} {n : ℕ} {k k' : SimplexCategoryᵒᵖ}

variable (n k) in
/-- The free symmetric spectrum on a simplex. -/
abbrev cell : SSet.SymmetricSpectrum.{u} :=
  freeSpectrum (SSet.stdSimplex.obj k.unop) n

variable (n k) in
/-- The simplex that generates the free symmetric spectrum. -/
def gen : ((cell.{u} n k).X n).obj k :=
  Quot.mk _ (.of (SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)))

/-- A simplex of a symmetric spectrum, as a morphism. -/
def point (x : (A.X n).obj k) : cell n k ⟶ A :=
  (freeHomEquiv _ n A).symm (SSet.yonedaEquiv (n := k.unop).symm x)

/-- The morphism of a simplex takes the generator to it. -/
theorem point_gen (x : (A.X n).obj k) : (Hom.app (point x) n).app k (gen n k) = x := by
  refine (yonedaEquiv_symm_app_objEquiv_symm (n := k.unop) x (𝟙 k.unop)).trans ?_
  rw [op_id]
  exact Functor.map_id_apply (A.X n) k x

/-- Morphisms that agree on the generator are equal. -/
theorem cell_hom_ext {f g : cell n k ⟶ A}
    (h : (Hom.app f n).app k (gen n k) = (Hom.app g n).app k (gen n k)) : f = g :=
  (freeHomEquiv _ n A).injective (SSet.yonedaEquiv.injective h)

/-- The morphism of a simplex is natural. -/
theorem point_comp (x : (A.X n).obj k) (f : A ⟶ B) :
    point x ≫ f = point ((Hom.app f n).app k x) :=
  cell_hom_ext ((congrArg ((Hom.app f n).app k) (point_gen x)).trans (point_gen _).symm)

end Point

/-! ### Stable cocycles -/

/-- Integration along the structure map. -/
def desc (n : ℕ) : ((A.X (n + 1)) _⦋n + 1⦌ → V) →+ ((A.X n) _⦋n⦌ → V) where
  toFun b := prismCochain (pullCochain (A.σ n) b)
  map_zero' := prismCochain_zero
  map_add' b b' := funext fun x => by simp [prismCochain, Finset.sum_add_distrib]

variable {V A} in
/-- The values of the integral along the structure map. -/
theorem desc_apply {n : ℕ} (b : (A.X (n + 1)) _⦋n + 1⦌ → V) (x : (A.X n) _⦋n⦌) :
    desc V A n b x = ∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) •
      b (st ((A.X n).σ k x) (stdSimplex.objMk₁ k.succ.castSucc)) :=
  rfl

/-- The cocycles of degree `n` of level `n` of a symmetric spectrum that vanish on the base point
and change with the sign of a permutation. -/
def levelCocycles (n : ℕ) : AddSubgroup ((A.X n) _⦋n⦌ → V) where
  carrier := {c | c (pt A n _) = 0 ∧ coboundary c = 0 ∧
    ∀ (γ : Equiv.Perm (Fin n)) x, c (mv γ x) = Equiv.Perm.sign γ • c x}
  zero_mem' := ⟨rfl, coboundary_zero, fun _ _ => (smul_zero _).symm⟩
  add_mem' {c c'} h h' := ⟨by simp [h.1, h'.1], ((coboundaryHom _ n).map_add c c').trans (by
      simp [h.2.1, h'.2.1]), fun γ x => by simp [h.2.2, h'.2.2]⟩
  neg_mem' {c} h := ⟨by simp [h.1], ((coboundaryHom _ n).map_neg c).trans (by
      simp [h.2.1]), fun γ x => by simp [h.2.2]⟩

/-- The stable cocycles of a symmetric spectrum. -/
def cocycles : AddSubgroup (∀ n, (A.X n) _⦋n⦌ → V) where
  carrier := {c | (∀ n, c n ∈ levelCocycles V A n) ∧ ∀ n, desc V A n (c (n + 1)) = c n}
  zero_mem' := ⟨fun n => (levelCocycles V A n).zero_mem, fun _ => map_zero _⟩
  add_mem' h h' := ⟨fun n => (levelCocycles V A n).add_mem (h.1 n) (h'.1 n), fun n =>
    (map_add _ _ _).trans (congrArg₂ _ (h.2 n) (h'.2 n))⟩
  neg_mem' h := ⟨fun n => (levelCocycles V A n).neg_mem (h.1 n), fun n =>
    (map_neg _ _).trans (congrArg _ (h.2 n))⟩

variable {V A B}

/-- Integration along the structure map is natural. -/
theorem desc_pullCochain (f : A ⟶ B) (n : ℕ) (b : (B.X (n + 1)) _⦋n + 1⦌ → V) :
    desc V A n (pullCochain (Hom.app f (n + 1)) b) = pullCochain (Hom.app f n) (desc V B n b) := by
  change prismCochain (pullCochain (A.σ n ≫ Hom.app f (n + 1)) b) = _
  rw [Hom.σ f n]
  exact prismCochain_pullCochain (Hom.app f n) (pullCochain (B.σ n) b)

/-- The cocycles of a level are natural. -/
theorem pullCochain_mem (f : A ⟶ B) {n : ℕ} {c : (B.X n) _⦋n⦌ → V} (hc : c ∈ levelCocycles V B n) :
    pullCochain (Hom.app f n) c ∈ levelCocycles V A n :=
  ⟨(congrArg c (hom_pt f n _)).trans hc.1, (coboundary_pullCochain _ c).trans
    (congrArg (pullCochain _) hc.2.1), fun γ x => (congrArg c (hom_mv f γ x)).trans (hc.2.2 γ _)⟩

/-- The restriction of stable cocycles along a morphism. -/
def pull (f : A ⟶ B) : cocycles V B →+ cocycles V A where
  toFun c := ⟨fun n => pullCochain (Hom.app f n) (c.1 n), fun n => pullCochain_mem f (c.2.1 n),
    fun n => (desc_pullCochain f n _).trans (congrArg _ (c.2.2 n))⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Restriction along a composition. -/
theorem pull_pull {C : SSet.SymmetricSpectrum.{u}} (f : A ⟶ B) (g : B ⟶ C) (c : cocycles V C) :
    pull f (pull g c) = pull (f ≫ g) c :=
  rfl

/-- A stable cocycle vanishes on the base points. -/
theorem pull_point_pt (n : ℕ) (k : SimplexCategoryᵒᵖ) (c : cocycles V A) :
    pull (point (pt A n k)) c = 0 := by
  have h : point (pt A n k) = toTrivial (cell n k) ≫ fromTrivial A :=
    cell_hom_ext (point_gen _)
  rw [h]
  exact Subtype.ext (funext fun m => funext fun _ => (c.2.1 m).1)

/-! ### The representing spectrum -/

/-- The morphism of the generator is the identity. -/
theorem pull_point_gen (n : ℕ) (k : SimplexCategoryᵒᵖ) (c : cocycles V (cell n k)) :
    pull (point (gen n k)) c = c := by
  have h : point (gen n k) = 𝟙 (cell n k) := cell_hom_ext (point_gen _)
  rw [h]
  rfl

/-- Successive restrictions to simplices. -/
theorem pull_point_pull {n m : ℕ} {k k' : SimplexCategoryᵒᵖ} (x : (A.X n).obj k)
    (y : ((cell n k).X m).obj k') (c : cocycles V A) :
    pull (point y) (pull (point x) c) = pull (point ((Hom.app (point x) m).app k' y)) c := by
  rw [pull_pull, point_comp]

/-- The restriction to a face, in two steps. -/
theorem pull_map {n : ℕ} {k k' : SimplexCategoryᵒᵖ} (x : (A.X n).obj k) (θ : k ⟶ k')
    (c : cocycles V A) : pull (point (((cell n k).X n).map θ (gen n k))) (pull (point x) c) =
      pull (point ((A.X n).map θ x)) c :=
  (pull_point_pull x _ c).trans (congrArg (fun y => pull (point y) c)
    ((map_app (Hom.app (point x) n) θ (gen n k)).symm.trans
      (congrArg ((A.X n).map θ) (point_gen x))))

/-- The restriction to a permuted simplex, in two steps. -/
theorem pull_mv {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : (A.X n).obj k) (γ : Equiv.Perm (Fin n))
    (c : cocycles V A) : pull (point (mv γ (gen n k))) (pull (point x) c) =
      pull (point (mv γ x)) c :=
  (pull_point_pull x _ c).trans (congrArg (fun y => pull (point y) c)
    ((hom_mv (point x) γ (gen n k)).trans (congrArg (mv γ) (point_gen x))))

/-- The restriction to a suspended simplex, in two steps. -/
theorem pull_st {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : (A.X n).obj k) (t : (Δ[1] : SSet.{u}).obj k)
    (c : cocycles V A) : pull (point (st (gen n k) t)) (pull (point x) c) =
      pull (point (st x t)) c :=
  (pull_point_pull x _ c).trans (congrArg (fun y => pull (point y) c)
    ((hom_st (point x) (gen n k) t).trans (congrArg (fun z => st z t) (point_gen x))))

variable (V) in
/-- The symmetric spectrum that represents stable cocycles, simplex by simplex. -/
def elements : Elements.{u} where
  X n :=
    { obj k := cocycles V (cell n k)
      map {k k'} θ := TypeCat.ofHom (pull (point (((cell.{u} n k).X n).map θ (gen n k))))
      map_id k := ConcreteCategory.hom_ext _ _ fun c => by
        refine Eq.trans ?_ (pull_point_gen n k c)
        exact congrArg (fun y => pull (point y) c)
          (Functor.map_id_apply ((cell n k).X n) k (gen n k))
      map_comp {k k' k''} θ θ' := ConcreteCategory.hom_ext _ _ fun c => by
        refine Eq.trans ?_ (pull_map _ θ' c).symm
        exact congrArg (fun y => pull (point y) c)
          (Functor.map_comp_apply ((cell n k).X n) θ θ' (gen n k)) }
  pt n k := (0 : cocycles V (cell n k))
  ac {n k} γ := pull (point (mv γ (gen n k)))
  st {n k} c t := pull (point (st (gen n k) t)) c
  map_pt _ _ _ _ := rfl
  map_ac n k k' θ γ c := (pull_map _ θ c).trans (Eq.trans (congrArg (fun y => pull (point y) c)
    (map_mv γ θ _)) (pull_mv _ γ c).symm)
  map_st n k k' θ c t := (pull_map _ θ c).trans (Eq.trans (congrArg (fun y => pull (point y) c)
    (map_st θ _ t)) (pull_st _ _ c).symm)
  ac_one n k c := (congrArg (fun y => pull (point y) c) (mv_refl _)).trans (pull_point_gen n k c)
  ac_mul n k γ δ c := ((pull_mv _ γ c).trans (congrArg (fun y => pull (point y) c)
    (mv_mv δ γ _))).symm
  ac_pt _ _ _ := map_zero _
  st_pt _ _ _ := map_zero _
  st_boundary n k c t ht := (congrArg (fun y => pull (point y) c) (st_boundary _ ht)).trans
    (pull_point_pt _ _ c)
  st_ac n k γ c t := (pull_st _ t c).trans (Eq.trans (congrArg (fun y => pull (point y) c)
    (st_mv γ _ t)) (pull_mv _ (up γ) c).symm)
  st_st n k c s t := (pull_st _ t c).trans (Eq.trans (congrArg (fun y => pull (point y) c)
    (st_st _ s t)) ((pull_mv _ (swp n) c).symm.trans (congrArg _ (pull_st _ s c).symm)))

variable (V) in
/-- The symmetric spectrum that represents stable cocycles. -/
def space : SSet.SymmetricSpectrum.{u} :=
  (elements V).spectrum

/-- The value of a restriction on the generator. -/
theorem pull_point_val {m : ℕ} (x : (A.X m) _⦋m⦌) (c : cocycles V A) :
    (pull (point x) c).1 m (gen m (op ⦋m⦌)) = c.1 m x :=
  congrArg (c.1 m) (point_gen x)

/-- A simplex of the representing spectrum, as a stable cocycle. -/
def toCocycle {n : ℕ} {k : SimplexCategoryᵒᵖ} (e : ((space V).X n).obj k) : cocycles V (cell n k) :=
  e

variable (V) in
/-- The universal stable cocycle. -/
def univ : cocycles V (space V) where
  val n e := (toCocycle e).1 n (gen n (op ⦋n⦌))
  property := by
    refine ⟨fun n => ⟨rfl, funext fun e => ?_, fun γ e => ?_⟩, fun n => funext fun e => ?_⟩
    · refine (Finset.sum_congr rfl fun j _ => ?_).trans
        (congrFun ((toCocycle e).2.1 n).2.1 (gen n (op ⦋n + 1⦌)))
      exact congrArg _ (pull_point_val _ (toCocycle e))
    · exact (pull_point_val _ (toCocycle e)).trans (((toCocycle e).2.1 n).2.2 γ _)
    · refine Eq.trans ?_ (congrFun ((toCocycle e).2.2 n) (gen n (op ⦋n⦌)))
      rw [desc_apply, desc_apply]
      refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
      have h := pull_point_val (st (((cell n (op ⦋n⦌)).X n).σ j (gen n (op ⦋n⦌)))
        (stdSimplex.objMk₁ j.succ.castSucc)) (toCocycle e)
      refine Eq.trans ?_ h
      exact congrArg (fun c : cocycles V _ => c.1 (n + 1) (gen (n + 1) (op ⦋n + 1⦌)))
        (pull_st _ _ (toCocycle e))

/-- The morphism that classifies a stable cocycle. -/
def classify (c : cocycles V A) : A ⟶ space V :=
  homOf (fun _ _ x => pull (point x) c) (fun _ _ _ θ x => pull_map x θ c)
    (fun n k => pull_point_pt n k c) (fun _ _ γ x => (pull_mv x γ c).symm)
    (fun _ _ x t => (pull_st x t c).symm)

/-- The universal stable cocycle restricts to the classified one. -/
theorem pull_classify (c : cocycles V A) : pull (classify c) (univ V) = c :=
  Subtype.ext (funext fun _ => funext fun x => pull_point_val x c)

/-- A simplex of the representing spectrum is the restriction of the universal stable cocycle. -/
theorem pull_point_univ {n : ℕ} {k : SimplexCategoryᵒᵖ} (e : ((space V).X n).obj k) :
    pull (point e) (univ V) = toCocycle e := by
  have h : point e = classify (toCocycle e) :=
    cell_hom_ext ((point_gen e).trans (pull_point_gen n k (toCocycle e)).symm)
  rw [h, pull_classify]

/-- Morphisms to the representing spectrum with the same stable cocycle are equal. -/
theorem space_hom_ext {f g : A ⟶ space V} (h : pull f (univ V) = pull g (univ V)) : f = g := by
  have e (f : A ⟶ space V) {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : (A.X n).obj k) :
      toCocycle ((Hom.app f n).app k x) = pull (point x) (pull f (univ V)) := by
    rw [← pull_point_univ, pull_pull, point_comp]
  exact hom_ext_app fun n k x => (e f x).trans ((congrArg _ h).trans (e g x).symm)

/-! ### The signs of the permutations -/

/-- The simplices of a level of the representing spectrum form an abelian group. -/
abbrev group (n : ℕ) (k : SimplexCategoryᵒᵖ) : AddCommGroup (((space V).X n).obj k) :=
  inferInstanceAs (AddCommGroup (cocycles V (cell n k)))

/-- A permutation, extended by one letter, has the same sign. -/
theorem sign_up {n : ℕ} (γ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (up γ) = Equiv.Perm.sign γ := by
  refine (Equiv.Perm.sign_symm_trans_trans (γ.sumCongr (Equiv.refl (Fin 1)))
    finSumFinEquiv).trans ?_
  exact (Equiv.Perm.sign_sumCongr γ 1).trans (by simp)

/-- The simplices of the free symmetric spectrum on a simplex come from base points and faces of the
generator by permutations and structure maps. -/
theorem cell_induction {n : ℕ} {k k' : SimplexCategoryᵒᵖ}
    {P : ∀ m, ((cell.{u} n k).X m).obj k' → Prop} (base : ∀ m, P m (pt _ m k'))
    (face : ∀ φ : k ⟶ k', P n (((cell n k).X n).map φ (gen n k)))
    (act : ∀ m (δ : Equiv.Perm (Fin m)) y, P m y → P m (mv δ y))
    (σ : ∀ m y t, P m y → P (m + 1) (st y t)) (m : ℕ) (y : ((cell n k).X m).obj k') : P m y := by
  induction y using Quot.ind with | mk w
  induction w with
  | base m => exact base m
  | of x =>
    have h : SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x) = x :=
      Equiv.symm_apply_apply _ _
    have h' : (SSet.stdSimplex.obj k.unop).map (SSet.stdSimplex.objEquiv x).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)) = x := by
      rw [SSet.stdSimplex.map_objEquiv_symm, Category.comp_id]
      exact h
    exact h' ▸ face (SSet.stdSimplex.objEquiv x).op
  | act δ w ih => exact act _ δ _ ih
  | σ w t ih => exact σ _ _ t ih

/-- A permutation of the generator permutes each simplex by a permutation of the same sign. -/
theorem point_mv_gen {n m : ℕ} {k k' : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n))
    (y : ((cell.{u} n k).X m).obj k') : y = pt (cell n k) m k' ∨ ∃ δ : Equiv.Perm (Fin m),
      Equiv.Perm.sign δ = Equiv.Perm.sign γ ∧
        (Hom.app (point (mv γ (gen n k))) m).app k' y = mv δ y := by
  induction m, y using cell_induction with
  | base m => exact .inl rfl
  | face φ => exact .inr ⟨γ, rfl, by rw [← map_app, point_gen, map_mv]⟩
  | act m δ y ih =>
    obtain rfl | ⟨δ', h, h'⟩ := ih
    · exact .inl (mv_pt δ)
    · refine .inr ⟨δ * δ' * δ⁻¹, ?_, ?_⟩
      · rw [map_mul, map_mul, map_inv, h, mul_comm (Equiv.Perm.sign δ), mul_inv_cancel_right]
      · rw [hom_mv, h', mv_mv, mv_mv]
        congr 1
        ext i
        simp
  | σ m y t ih =>
    obtain rfl | ⟨δ', h, h'⟩ := ih
    · exact .inl (st_pt t)
    · exact .inr ⟨up δ', (sign_up δ').trans h, by rw [hom_st, h', st_mv]⟩

/-- An odd permutation acts on the representing spectrum by the sign `-1`. -/
theorem toCocycle_mv {n : ℕ} {k : SimplexCategoryᵒᵖ} {γ : Equiv.Perm (Fin n)}
    (hγ : Equiv.Perm.sign γ = -1) (e : ((space V).X n).obj k) :
    toCocycle (mv γ e) = -toCocycle e := by
  refine Subtype.ext (funext fun m => funext fun y => ?_)
  change (toCocycle e).1 m ((Hom.app (point (mv γ (gen n k))) m).app _ y) = -(toCocycle e).1 m y
  obtain rfl | ⟨δ, h, h'⟩ := point_mv_gen γ y
  · rw [hom_pt, ((toCocycle e).2.1 m).1, neg_zero]
  · rw [h', ((toCocycle e).2.1 m).2.2, h, hγ, Units.neg_smul, one_smul]

/-- The exchange of the last two letters is odd. -/
theorem sign_swp (n : ℕ) : Equiv.Perm.sign (swp n) = -1 := by
  refine (Equiv.Perm.sign_symm_trans_trans ((Equiv.refl (Fin n)).sumCongr
    (Equiv.swap (0 : Fin 2) 1)) finSumFinEquiv).trans ?_
  exact (Equiv.Perm.sign_sumCongr 1 (Equiv.swap (0 : Fin 2) 1)).trans (by simp)

end ComplementaryLemmas.StableCocycle

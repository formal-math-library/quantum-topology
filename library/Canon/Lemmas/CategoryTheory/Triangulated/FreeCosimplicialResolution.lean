import Canon.Lemmas.CategoryTheory.Triangulated.ResolutionTower
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Tactic.Ring

/-!
# The free resolution of a cocartesian section over the semisimplices

Let exact functors `G n` be the evaluations at the simplices of a triangulated category of
sections and let the maps out of the values of a fixed object `x` be transported along the
injective maps of simplices, as they are when `x` is a coCartesian section.  Only these maps
occur: smooth maps contain the cofaces of a smooth nerve and not its codegeneracies.  If `L n`
is free on the value of `x` at `[n]`, with values the sums of its translates, then the `L n` with the alternating sums of the
faces resolve `x`, levelwise split by the cone on the first vertex, zero on the faces that contain it.

## Main definitions and results

* `CategoryTheory.Pretriangulated.SimplexTransport`: the transport of maps out of `x`.
* `CategoryTheory.Pretriangulated.SimplexTransport.coboundary`: the alternating sum of cofaces.
* `CategoryTheory.Pretriangulated.SimplexTransport.IsFree`: the free objects.
* `CategoryTheory.Pretriangulated.SimplexTransport.IsFree.comp_map_d_comp`: maps out of the free
  objects are cochains.
* `CategoryTheory.Pretriangulated.SimplexTransport.IsFree.isLevelwiseResolution`: the resolution.
-/

universe v v' u u'

noncomputable section

open CategoryTheory Limits Simplicial

namespace SemiSimplexCategory

/-- The face missing a vertex. -/
abbrev semiFace {n : ℕ} (i : Fin (n + 2)) : ⦋n⦌ₛ ⟶ ⦋n + 1⦌ₛ :=
  homEquiv.symm (Fin.succAboveOrderEmb i)

/-- The map of simplices of a semisimplex. -/
def simplexHom {n m : ℕ} (θ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) : ⦋n⦌ ⟶ ⦋m⦌ :=
  toSimplexCategory.map θ

instance {n m : ℕ} (θ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) : Mono (simplexHom θ) :=
  inferInstanceAs (Mono (toSimplexCategory.map θ))

/-- The maps of simplices compose. -/
theorem simplexHom_comp {n m l : ℕ} (θ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) (θ' : ⦋m⦌ₛ ⟶ ⦋l⦌ₛ) :
    simplexHom (θ ≫ θ') = simplexHom θ ≫ simplexHom θ' :=
  toSimplexCategory.map_comp θ θ'

/-- A face is a coface of simplices. -/
theorem simplexHom_semiFace {n : ℕ} (i : Fin (n + 2)) :
    simplexHom (semiFace i) = SimplexCategory.δ i := by
  ext k
  simp [simplexHom, toSimplexCategory, semiFace, SimplexCategory.δ]

/-- The vertex `0`. -/
abbrev firstVertex (m : ℕ) : ⦋0⦌ₛ ⟶ ⦋m⦌ₛ :=
  homEquiv.symm (OrderEmbedding.ofStrictMono (fun _ => 0) fun i j h =>
    absurd h (by simp [Subsingleton.elim (α := Fin 1) i j]))

/-- A semisimplex that avoids the vertex `0`, with this vertex put first. -/
def coneHom {n m : ℕ} (θ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) (h : homEquiv θ 0 ≠ 0) : ⦋n + 1⦌ₛ ⟶ ⦋m⦌ₛ :=
  homEquiv.symm (OrderEmbedding.ofStrictMono
    (Fin.cases (motive := fun _ => Fin (m + 1)) 0 fun i => homEquiv θ i)
    fun i j hij => by
      induction j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero i)
      | succ j =>
        induction i using Fin.cases with
        | zero =>
          exact (Fin.pos_of_ne_zero h).trans_le ((homEquiv θ).le_iff_le.2 (Fin.zero_le j))
        | succ i => exact (homEquiv θ).strictMono (Fin.succ_lt_succ_iff.1 hij))

/-- The first vertex of a cone is `0`. -/
theorem homEquiv_coneHom_zero {n m : ℕ} (θ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) (h : homEquiv θ 0 ≠ 0) :
    homEquiv (coneHom θ h) 0 = 0 := by
  simp only [coneHom, Equiv.apply_symm_apply]
  rfl

/-- The other vertices of a cone are those of the semisimplex. -/
theorem homEquiv_coneHom_succ {n m : ℕ} (θ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) (h : homEquiv θ 0 ≠ 0)
    (i : Fin (n + 1)) : homEquiv (coneHom θ h) i.succ = homEquiv θ i := by
  simp only [coneHom, Equiv.apply_symm_apply]
  rfl

/-- The vertices of a face. -/
theorem homEquiv_face_comp {n m : ℕ} (θ : ⦋n + 1⦌ₛ ⟶ ⦋m⦌ₛ) (i : Fin (n + 2))
    (k : Fin (n + 1)) : homEquiv (semiFace i ≫ θ) k = homEquiv θ (i.succAbove k) := by
  simp only [semiFace, homEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- The first vertex of a face that does not miss it. -/
theorem homEquiv_face_succ_comp_zero {n m : ℕ} (θ : ⦋n + 1⦌ₛ ⟶ ⦋m⦌ₛ) (i : Fin (n + 1)) :
    homEquiv (semiFace i.succ ≫ θ) 0 = homEquiv θ 0 :=
  (homEquiv_face_comp θ _ 0).trans (congrArg _ (Fin.succ_succAbove_zero i))

/-- Leaving out the new vertex. -/
theorem face_zero_coneHom {n m : ℕ} (θ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) (h : homEquiv θ 0 ≠ 0) :
    semiFace 0 ≫ coneHom θ h = θ :=
  hom_ext (DFunLike.ext _ _ fun k => (homEquiv_face_comp _ _ k).trans
    ((congrArg _ (Fin.zero_succAbove (i := k))).trans (homEquiv_coneHom_succ θ h k)))

/-- Leaving out another vertex. -/
theorem face_succ_coneHom {n m : ℕ} (θ : ⦋n + 1⦌ₛ ⟶ ⦋m⦌ₛ) (h : homEquiv θ 0 ≠ 0)
    (i : Fin (n + 2)) (h' : homEquiv (semiFace i ≫ θ) 0 ≠ 0) :
    semiFace i.succ ≫ coneHom θ h = coneHom (semiFace i ≫ θ) h' :=
  hom_ext (DFunLike.ext _ _ fun k => (homEquiv_face_comp _ _ k).trans (by
    induction k using Fin.cases with
    | zero =>
      exact (congrArg _ (Fin.succ_succAbove_zero i)).trans
        ((homEquiv_coneHom_zero θ h).trans (homEquiv_coneHom_zero _ h').symm)
    | succ k =>
      exact (congrArg _ (Fin.succ_succAbove_succ i k)).trans ((homEquiv_coneHom_succ θ h _).trans
        ((homEquiv_face_comp θ i k).symm.trans (homEquiv_coneHom_succ _ h' k).symm))))

/-- The vertices of a semisimplex avoiding `0` are not `0`. -/
theorem homEquiv_comp_zero_ne {n n' m : ℕ} (φ : ⦋n'⦌ₛ ⟶ ⦋n⦌ₛ) (θ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ)
    (h : homEquiv θ 0 ≠ 0) : homEquiv (φ ≫ θ) 0 ≠ 0 :=
  by
    rw [homEquiv_comp]
    exact ((Fin.pos_of_ne_zero h).trans_le
      ((homEquiv θ).le_iff_le.2 (Fin.zero_le (homEquiv φ 0)))).ne'

/-- Leaving out the only other vertex. -/
theorem face_one_coneHom {m : ℕ} (θ : ⦋0⦌ₛ ⟶ ⦋m⦌ₛ) (h : homEquiv θ 0 ≠ 0) :
    semiFace 1 ≫ coneHom θ h = firstVertex m :=
  hom_ext (DFunLike.ext _ _ fun k => (homEquiv_face_comp _ _ k).trans (by
    obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact (homEquiv_coneHom_zero θ h).trans (by simp only [firstVertex, Equiv.apply_symm_apply]; rfl)))

/-- A semisimplex through `0` is the cone of its face opposite `0`. -/
theorem coneHom_face_zero {n m : ℕ} (θ : ⦋n + 1⦌ₛ ⟶ ⦋m⦌ₛ) (h : homEquiv θ 0 = 0)
    (h' : homEquiv (semiFace 0 ≫ θ) 0 ≠ 0) : coneHom (semiFace 0 ≫ θ) h' = θ :=
  hom_ext (DFunLike.ext _ _ fun k => by
    induction k using Fin.cases with
    | zero => exact (homEquiv_coneHom_zero _ h').trans h.symm
    | succ k =>
      exact (homEquiv_coneHom_succ _ h' k).trans
        ((homEquiv_face_comp θ 0 k).trans (congrArg _ (Fin.zero_succAbove (i := k)))))

/-- The face opposite `0` avoids it. -/
theorem homEquiv_face_zero_comp_ne {n m : ℕ} (θ : ⦋n + 1⦌ₛ ⟶ ⦋m⦌ₛ) :
    homEquiv (semiFace 0 ≫ θ) 0 ≠ 0 := by
  rw [homEquiv_face_comp]
  exact (lt_of_le_of_lt (Fin.zero_le _)
    ((homEquiv θ).strictMono (Fin.succ_pos (0 : Fin (n + 1))))).ne'

end SemiSimplexCategory

namespace CategoryTheory.Pretriangulated

open SemiSimplexCategory (semiFace simplexHom coneHom firstVertex)

variable {S : Type u} [Category.{v} S] [Preadditive S]
  {E : ℕ → Type u'} [∀ n, Category.{v'} (E n)] [∀ n, Preadditive (E n)]

/-- Transport along injective maps of simplices of the maps out of the values of `x`, natural in
the target and fixing the identity of `x`. -/
structure SimplexTransport (G : ∀ n, S ⥤ E n) (x : S) where
  /-- The transport along an injective map of simplices. -/
  act {n m : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌) [Mono θ] (M : S) :
    ((G n).obj x ⟶ (G n).obj M) →+ ((G m).obj x ⟶ (G m).obj M)
  /-- Identities act trivially. -/
  act_id {n : ℕ} (M : S) (a : (G n).obj x ⟶ (G n).obj M) : act (𝟙 _) M a = a
  /-- Transport along a composite. -/
  act_comp {n m l : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌) (θ' : ⦋m⦌ ⟶ ⦋l⦌) [Mono θ] [Mono θ'] (M : S)
    (a : (G n).obj x ⟶ (G n).obj M) : act (θ ≫ θ') M a = act θ' M (act θ M a)
  /-- Transport is natural in the target. -/
  act_natural {n m : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌) [Mono θ] {M M' : S} (f : M ⟶ M')
    (a : (G n).obj x ⟶ (G n).obj M) :
      act θ M' (a ≫ (G n).map f) = act θ M a ≫ (G m).map f
  /-- The identity of `x` is transported to itself. -/
  act_self {n m : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌) [Mono θ] : act θ x (𝟙 _) = 𝟙 _

namespace SimplexTransport

variable {G : ∀ n, S ⥤ E n} {x : S} (A : SimplexTransport G x)

omit [Preadditive S] in
/-- Transport depends only on the map. -/
theorem act_congr {n m : ℕ} {θ θ' : ⦋n⦌ ⟶ ⦋m⦌} [Mono θ] [Mono θ'] (h : θ = θ') (M : S)
    (a : (G n).obj x ⟶ (G n).obj M) : A.act θ M a = A.act θ' M a := by
  subst h
  rfl

/-- The alternating sum of the cofaces. -/
def coboundary (M : S) (n : ℕ) :
    ((G n).obj x ⟶ (G n).obj M) →+ ((G (n + 1)).obj x ⟶ (G (n + 1)).obj M) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • A.act (SimplexCategory.δ i) M

omit [Preadditive S] in
/-- The coboundary on a map. -/
theorem coboundary_apply (M : S) (n : ℕ) (a : (G n).obj x ⟶ (G n).obj M) :
    A.coboundary M n a =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • A.act (SimplexCategory.δ i) M a := by
  exact (map_sum (AddMonoidHom.eval a) _ _).trans (Finset.sum_congr rfl fun i _ => rfl)

omit [Preadditive S] in
/-- The coboundary is natural in the target. -/
theorem coboundary_natural {M M' : S} (f : M ⟶ M') {n : ℕ} (a : (G n).obj x ⟶ (G n).obj M) :
    A.coboundary M' n (a ≫ (G n).map f) = A.coboundary M n a ≫ (G (n + 1)).map f := by
  simp only [coboundary_apply, A.act_natural, Preadditive.sum_comp, Preadditive.zsmul_comp]

omit [Preadditive S] in
/-- The coboundary squares to zero. -/
theorem coboundary_coboundary (M : S) (n : ℕ) (a : (G n).obj x ⟶ (G n).obj M) :
    A.coboundary M (n + 1) (A.coboundary M n a) = 0 := by
  simp only [coboundary_apply, map_sum, map_zsmul, Finset.smul_sum, smul_smul, ← pow_add,
    ← A.act_comp]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  let T : Finset (Fin (n + 2) × Fin (n + 1 + 2)) :=
    Finset.univ.filter fun p => (p.2 : ℕ) ≤ (p.1 : ℕ)
  rw [← Finset.sum_add_sum_compl T, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij
    (fun p hp => (p.2.castLT
      (lt_of_le_of_lt (Finset.mem_filter.mp hp).2 p.1.isLt), p.1.succ))
    ?_ ?_ ?_ ?_
  · intro p hp
    have := (Finset.mem_filter.mp hp).2
    simp only [T, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ, Fin.val_castLT]
    omega
  · rintro ⟨j, i⟩ hp ⟨j', i'⟩ hp' h
    simp only [Prod.mk.injEq] at h
    have h' := congrArg Fin.val h.1
    simp only [Fin.val_castLT] at h'
    exact Prod.ext (Fin.succ_injective _ h.2) (Fin.ext h')
  · rintro ⟨j, i⟩ hp
    simp only [T, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hp
    have hi : i ≠ 0 := by
      rintro rfl
      simp at hp
    refine ⟨(i.pred hi, j.castSucc), ?_, ?_⟩
    · simp only [T, Finset.mem_filter_univ, Fin.val_castSucc, Fin.val_pred]
      omega
    · simp
  · rintro ⟨j, i⟩ hp
    have hle := (Finset.mem_filter.mp hp).2
    have hi : i = (i.castLT (lt_of_le_of_lt hle j.isLt)).castSucc := by simp
    have he : SimplexCategory.δ j ≫ SimplexCategory.δ i =
        SimplexCategory.δ (i.castLT (lt_of_le_of_lt hle j.isLt)) ≫ SimplexCategory.δ j.succ := by
      conv_lhs => rw [hi]
      exact (SimplexCategory.δ_comp_δ (by exact hle)).symm
    rw [← neg_zsmul]
    refine congrArg₂ (fun c z => c • z) ?_ (A.act_congr he M a)
    simp only [Fin.val_succ, Fin.val_castLT, pow_add, pow_succ]
    ring

/-- Free objects on the values of `x`, whose values are the sums of the transports. -/
structure IsFree (L : ℕ → S) (η : ∀ n, (G n).obj x ⟶ (G n).obj (L n)) : Prop where
  /-- Maps out of a free object are the maps out of the value of `x`. -/
  bijective : ∀ n M, Function.Bijective fun g : L n ⟶ M => η n ≫ (G n).map g
  /-- Maps out of the values of a free object are given on the transports. -/
  bijective_values : ∀ n m (Y : E m), Function.Bijective
    fun (b : (G m).obj (L n) ⟶ Y) (θ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) =>
      A.act (simplexHom θ) (L n) (η n) ≫ b

variable {A} {L : ℕ → S} {η : ∀ n, (G n).obj x ⟶ (G n).obj (L n)} (h : A.IsFree L η)

/-- The differential of the free resolution. -/
def IsFree.d (n : ℕ) : L (n + 1) ⟶ L n :=
  ((h.bijective (n + 1) (L n)).2 (A.coboundary (L n) n (η n))).choose

/-- The augmentation of the free resolution. -/
def IsFree.e : L 0 ⟶ x :=
  ((h.bijective 0 x).2 (𝟙 _)).choose

omit [Preadditive S] in
/-- The differential on the generator. -/
theorem IsFree.comp_map_d (n : ℕ) :
    η (n + 1) ≫ (G (n + 1)).map (h.d n) = A.coboundary (L n) n (η n) :=
  ((h.bijective (n + 1) (L n)).2 (A.coboundary (L n) n (η n))).choose_spec

omit [Preadditive S] in
/-- The augmentation on the generator. -/
theorem IsFree.comp_map_e : η 0 ≫ (G 0).map h.e = 𝟙 _ :=
  ((h.bijective 0 x).2 (𝟙 _)).choose_spec

omit [Preadditive S] in
/-- **Composition with the differential is the coboundary.** -/
theorem IsFree.comp_map_d_comp (n : ℕ) {M : S} (g : L n ⟶ M) :
    η (n + 1) ≫ (G (n + 1)).map (h.d n ≫ g) = A.coboundary M n (η n ≫ (G n).map g) := by
  rw [Functor.map_comp, ← Category.assoc, h.comp_map_d, A.coboundary_natural]

omit [Preadditive S] in
/-- Composition with the augmentation is evaluation at the first simplex. -/
theorem IsFree.comp_map_e_comp {M : S} (g : x ⟶ M) :
    η 0 ≫ (G 0).map (h.e ≫ g) = (G 0).map g := by
  rw [Functor.map_comp, reassoc_of% h.comp_map_e]

section Resolution

variable [∀ n, (G n).Additive]
include h

/-- The differential squares to zero. -/
theorem IsFree.d_comp_d (n : ℕ) : h.d (n + 1) ≫ h.d n = 0 :=
  (h.bijective (n + 2) _).1 (by
    change η (n + 2) ≫ (G (n + 2)).map (h.d (n + 1) ≫ h.d n) = η (n + 2) ≫ (G (n + 2)).map 0
    rw [h.comp_map_d_comp, h.comp_map_d, A.coboundary_coboundary, Functor.map_zero, comp_zero])

/-- The differential lies over `x`. -/
theorem IsFree.d_comp_e : h.d 0 ≫ h.e = 0 :=
  (h.bijective 1 _).1 (by
    change η 1 ≫ (G 1).map (h.d 0 ≫ h.e) = η 1 ≫ (G 1).map 0
    rw [h.comp_map_d_comp, h.comp_map_e, Functor.map_zero, comp_zero, coboundary_apply,
      Fin.sum_univ_two]
    simp [A.act_self])

variable [HasShift S ℤ] [∀ n, HasShift (E n) ℤ] [∀ n, (G n).CommShift ℤ]

/-- **The free objects resolve `x`, with split exact values.** -/
theorem IsFree.isLevelwiseResolution : IsLevelwiseResolution G x L h.d h.e := by
  -- the extra degeneracy on the values
  let gen : ∀ {n m : ℕ}, (⦋n⦌ₛ ⟶ ⦋m⦌ₛ) → ((G m).obj x ⟶ (G m).obj (L n)) :=
    fun {n m} θ => A.act (simplexHom θ) (L n) (η n)
  have hex : ∀ n m, ∃ k : (G m).obj (L n) ⟶ (G m).obj (L (n + 1)), ∀ θ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ,
      gen θ ≫ k = if h : SemiSimplexCategory.homEquiv θ 0 = 0 then 0 else gen (coneHom θ h) :=
    fun n m => by
      obtain ⟨k, hk⟩ := (h.bijective_values n m _).2 fun θ =>
        if h : SemiSimplexCategory.homEquiv θ 0 = 0 then 0 else gen (coneHom θ h)
      exact ⟨k, fun θ => congrFun hk θ⟩
  choose k hk using hex
  let k₀ : ∀ m, (G m).obj x ⟶ (G m).obj (L 0) := fun m => gen (firstVertex m)
  have hd : ∀ {n m : ℕ} (θ : ⦋n + 1⦌ₛ ⟶ ⦋m⦌ₛ), gen θ ≫ (G m).map (h.d n) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • gen (semiFace i ≫ θ) :=
    fun {n m} θ => by
      rw [← A.act_natural, h.comp_map_d, coboundary_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, ← A.act_comp]
      refine congrArg (fun z => (-1 : ℤ) ^ (i : ℕ) • z) (A.act_congr ?_ _ _)
      rw [SemiSimplexCategory.simplexHom_comp, SemiSimplexCategory.simplexHom_semiFace]
  have he : ∀ {m : ℕ} (θ : ⦋0⦌ₛ ⟶ ⦋m⦌ₛ), gen θ ≫ (G m).map h.e = 𝟙 _ := fun θ => by
    rw [← A.act_natural, h.comp_map_e, A.act_self]
  have hk₀ : ∀ {n m : ℕ} (θ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ), SemiSimplexCategory.homEquiv θ 0 = 0 →
      gen θ ≫ k n m = 0 := fun θ h0 => (hk _ _ θ).trans (dif_pos h0)
  have hk₁ : ∀ {n m : ℕ} (θ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) (h0 : SemiSimplexCategory.homEquiv θ 0 ≠ 0),
      gen θ ≫ k n m = gen (coneHom θ h0) := fun θ h0 => (hk _ _ θ).trans (dif_neg h0)
  have hsucc : ∀ n m, (G m).map (h.d n) ≫ k n m + k (n + 1) m ≫ (G m).map (h.d (n + 1)) = 𝟙 _ :=
    fun n m => (h.bijective_values (n + 1) m _).1 (funext fun θ => by
      change gen θ ≫ (_ + _) = gen θ ≫ 𝟙 _
      rw [Category.comp_id, Preadditive.comp_add, reassoc_of% hd, Preadditive.sum_comp]
      simp only [Preadditive.zsmul_comp]
      by_cases h0 : SemiSimplexCategory.homEquiv θ 0 = 0
      · rw [← Category.assoc (gen θ), hk₀ θ h0, zero_comp, add_zero, Fin.sum_univ_succ,
          hk₁ _ (SemiSimplexCategory.homEquiv_face_zero_comp_ne θ),
          SemiSimplexCategory.coneHom_face_zero θ h0,
          Finset.sum_eq_zero fun i _ => by
            rw [hk₀ _ ((SemiSimplexCategory.homEquiv_face_succ_comp_zero θ i).trans h0), zsmul_zero]]
        simp
      · rw [← Category.assoc (gen θ), hk₁ θ h0, hd (coneHom θ h0), Fin.sum_univ_succ (n := n + 2),
          SemiSimplexCategory.face_zero_coneHom]
        simp only [SemiSimplexCategory.face_succ_coneHom θ h0 _
            (SemiSimplexCategory.homEquiv_comp_zero_ne _ θ h0),
          hk₁ _ (SemiSimplexCategory.homEquiv_comp_zero_ne _ θ h0), Fin.val_succ, pow_succ,
          Fin.val_zero, pow_zero, one_zsmul, mul_neg, mul_one, neg_zsmul, Finset.sum_neg_distrib]
        abel)
  have hzero : ∀ m, (G m).map h.e ≫ k₀ m + k 0 m ≫ (G m).map (h.d 0) = 𝟙 _ :=
    fun m => (h.bijective_values 0 m _).1 (funext fun θ => by
      change gen θ ≫ (_ + _) = gen θ ≫ 𝟙 _
      rw [Category.comp_id, Preadditive.comp_add, reassoc_of% he]
      by_cases h0 : SemiSimplexCategory.homEquiv θ 0 = 0
      · rw [← Category.assoc (gen θ), hk₀ θ h0, zero_comp, add_zero]
        refine congrArg gen (SemiSimplexCategory.hom_ext (DFunLike.ext _ _ fun i => ?_))
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact (by simp only [firstVertex, Equiv.apply_symm_apply]; rfl : _ = (0 : Fin (m + 1))).trans
          h0.symm
      · rw [← Category.assoc (gen θ), hk₁ θ h0, hd (coneHom θ h0), Fin.sum_univ_two,
          SemiSimplexCategory.face_zero_coneHom, SemiSimplexCategory.face_one_coneHom]
        simp [k₀])
  refine ⟨h.d_comp_d, h.d_comp_e, fun m Y a => ⟨a ≫ k₀ m, ?_⟩, fun m Y a ha => ?_,
    fun n m Y a ha => ?_, fun n i M f hf => ?_⟩
  · rw [Category.assoc, he, Category.comp_id]
  · refine ⟨a ≫ k 0 m, ?_⟩
    conv_rhs => rw [← Category.comp_id a, ← hzero m, Preadditive.comp_add, reassoc_of% ha]
    simp
  · refine ⟨a ≫ k (n + 1) m, ?_⟩
    conv_rhs => rw [← Category.comp_id a, ← hsucc n m, Preadditive.comp_add, reassoc_of% ha]
    simp
  · obtain ⟨g, hg⟩ := (shiftFunctor S i).map_surjective (f ≫ (shiftNegShift M i).inv)
    have hg0 : (G n).map g = 0 := (shiftFunctor (E n) i).map_injective (by
      rw [Functor.map_zero, ← cancel_epi (((G n).commShiftIso i).hom.app (L n)),
        ← (G n).commShiftIso_hom_naturality, hg, Functor.map_comp, hf n, zero_comp, zero_comp,
        comp_zero])
    have hg' : g = 0 := (h.bijective n _).1 (by
      change η n ≫ (G n).map g = η n ≫ (G n).map 0
      rw [hg0, Functor.map_zero])
    rw [hg', Functor.map_zero] at hg
    exact (cancel_mono (shiftNegShift M i).inv).1 (hg.symm.trans zero_comp.symm)

end Resolution

end SimplexTransport

end CategoryTheory.Pretriangulated

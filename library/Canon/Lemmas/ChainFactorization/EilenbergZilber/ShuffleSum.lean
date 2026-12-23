import Canon.Lemmas.ChainFactorization.EilenbergZilber.Combinatorics
import Canon.Lemmas.ChainFactorization.EilenbergZilber.Simplices

/-!
# The signed sum over shuffles

Let `K`, `L` and `M` be simplicial sets and let each pair of simplices of `K` and `L` of equal
dimension have a simplex of `M`, naturally. The signed sum over shuffles is then a chain map from
the tensor product of the chains of `K` and `L` to the chains of `M`.

## Main definitions

* `ChainFactorization.EilenbergZilber.ezHom`: the chain map.
-/

open CategoryTheory Limits Simplicial MonoidalCategory Opposite
open scoped TensorProduct

universe u

noncomputable section

namespace ChainFactorization.EilenbergZilber

variable {R : Type u} [CommRing R]

section Shuffle

open Finset

variable (R) {K L M : SSet.{u}} (pr : ∀ n : ℕ, K _⦋n⦌ → L _⦋n⦌ → M _⦋n⦌)

open Classical in
/-- The elementary chain of the simplex `(a ∘ f, b ∘ g)` of `M` (zero unless `f`, `g` are
monotone). -/
def Fmk' (n p q : ℕ) (a : K _⦋p⦌) (b : L _⦋q⦌) (f g : ℕ → ℕ) :
    ModuleCat.of R R ⟶ (M.chainComplex (ModuleCat.of R R)).X n :=
  if h : Monotone f ∧ Monotone g then
    M.ιChainComplex (R := ModuleCat.of R R)
      (pr _ (K.map (gop n p f h.1).op a) (L.map (gop n q g h.2).op b))
  else 0

/-- `Fmk'` of `f`, `g` read on `[0, n]` only. -/
def Fmk (n p q : ℕ) (a : K _⦋p⦌) (b : L _⦋q⦌) (f g : ℕ → ℕ) :
    ModuleCat.of R R ⟶ (M.chainComplex (ModuleCat.of R R)).X n :=
  Fmk' R pr n p q a b (fun x => f (min x n)) (fun x => g (min x n))

/-- The shuffle sum `∑_{(μ, ν)} sgn(μ, ν) (s_ν a, s_μ b)` of a `p`-simplex and a `q`-simplex,
in degree `n = p + q`. -/
def ezF (n p q : ℕ) (a : K _⦋p⦌) (b : L _⦋q⦌) :
    ModuleCat.of R R ⟶ (M.chainComplex (ModuleCat.of R R)).X n :=
  ∑ S ∈ (range n).powersetCard p, EZ.sgn p S •
    Fmk R pr n p q a b (EZ.lv S) (fun x => x - EZ.lv S x)

variable {R pr}

/-- The level in the second direction is monotone. -/
theorem EZ.bmono (S : Finset ℕ) : Monotone fun x => x - EZ.lv S x :=
  monotone_nat_of_le_succ fun x => by
    have := EZ.lv_succ S x
    have := EZ.lv_le S x
    split_ifs at * <;> omega

/-- The elementary chain along monotone functions. -/
theorem Fmk_eq {n p q : ℕ} (a : K _⦋p⦌) (b : L _⦋q⦌) {f g : ℕ → ℕ} (hf : Monotone f)
    (hg : Monotone g) :
    Fmk R pr n p q a b f g = M.ιChainComplex (R := ModuleCat.of R R)
      (pr _ (K.map (gop n p f hf).op a) (L.map (gop n q g hg).op b)) := by
  have hf' : Monotone fun x => f (min x n) := hf.comp fun _ _ h => min_le_min_right n h
  have hg' : Monotone fun x => g (min x n) := hg.comp fun _ _ h => min_le_min_right n h
  rw [Fmk, Fmk', dif_pos ⟨hf', hg'⟩, gop_ext hf' hf (fun i hi => by rw [min_eq_left hi]),
    gop_ext hg' hg (fun i hi => by rw [min_eq_left hi])]

/-- The elementary chain depends on the functions on the vertices only. -/
theorem Fmk_congr {n p q : ℕ} (a : K _⦋p⦌) (b : L _⦋q⦌) (f f' g g' : ℕ → ℕ)
    (hf : ∀ x ≤ n, f x = f' x) (hg : ∀ x ≤ n, g x = g' x) :
    Fmk R pr n p q a b f g = Fmk R pr n p q a b f' g' := by
  have e1 : (fun x => f (min x n)) = fun x => f' (min x n) :=
    funext fun x => hf _ (min_le_right _ _)
  have e2 : (fun x => g (min x n)) = fun x => g' (min x n) :=
    funext fun x => hg _ (min_le_right _ _)
  unfold Fmk; rw [e1, e2]

/-- The elementary chain of functions that agree after clipping. -/
theorem Fmk_eq_of {n p q : ℕ} (a : K _⦋p⦌) (b : L _⦋q⦌) {f f' g g' : ℕ → ℕ} (hf : Monotone f)
    (hf' : Monotone f') (hg : Monotone g) (hg' : Monotone g')
    (ef : ∀ x ≤ n, min (f x) p = min (f' x) p) (eg : ∀ x ≤ n, min (g x) q = min (g' x) q) :
    M.ιChainComplex (R := ModuleCat.of R R)
      (pr n (K.map (gop n p f hf).op a) (L.map (gop n q g hg).op b)) =
      Fmk R pr n p q a b f' g' := by
  rw [Fmk_eq a b hf' hg', gop_ext hf hf' ef, gop_ext hg hg' eg]

variable (hpr : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : K _⦋n⦌) (b : L _⦋n⦌),
  M.map θ.op (pr _ a b) = pr _ (K.map θ.op a) (L.map θ.op b))
include hpr in
/-- The boundary of the shuffle sum as the sum over all faces of all shuffles. -/
theorem ezF_d {n p q : ℕ} (a : K _⦋p⦌) (b : L _⦋q⦌) :
    ezF R pr (n + 1) p q a b ≫ (M.chainComplex (ModuleCat.of R R)).d (n + 1) n =
      ∑ x ∈ EZ.P n p, EZ.w p (Fmk R pr n p q a b) x := by
  rw [ezF, Preadditive.sum_comp, EZ.P, sum_product]
  refine sum_congr rfl fun S _ => ?_
  rw [Preadditive.zsmul_comp, Fmk_eq a b (EZ.lv_mono S) (EZ.bmono S), ι_d_gop, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul, hpr, map_map_gop, map_map_gop]
  unfold EZ.w
  congr 1
  exact Fmk_eq_of a b _ ((EZ.lv_mono S).comp (skip_mono i)) _ ((EZ.bmono S).comp (skip_mono i))
    (fun x hx => by
      rw [min_eq_left (a := if x < i then x else x + 1) (by split_ifs <;> omega)]; try rfl)
    (fun x hx => by
      rw [min_eq_left (a := if x < i then x else x + 1) (by split_ifs <;> omega)]; try rfl)

/-- A shuffle of a face of the first simplex. -/
theorem Fmk_faceK {n p q : ℕ} (a : K _⦋p⦌) (b : L _⦋q⦌) (j : ℕ) (S : Finset ℕ)
    (hS : ∀ y, EZ.lv S y ≤ p - 1) :
    Fmk R pr n (p - 1) q (K.map (gop (p - 1) p _ (skip_mono j)).op a) b (EZ.lv S)
        (fun x => x - EZ.lv S x) =
      Fmk R pr n p q a b (fun y => EZ.skp j (EZ.lv S y)) (fun x => x - EZ.lv S x) := by
  rw [Fmk_eq _ b (EZ.lv_mono S) (EZ.bmono S), map_map_gop]
  exact Fmk_eq_of a b _ ((skip_mono j).comp (EZ.lv_mono S)) _ (EZ.bmono S)
    (fun x _ => by rw [min_eq_left (a := EZ.lv S x) (hS x)]; try rfl) (fun x _ => rfl)

/-- A shuffle of a face of the second simplex. -/
theorem Fmk_faceL {n p q : ℕ} (a : K _⦋p⦌) (b : L _⦋q⦌) (j : ℕ) (S : Finset ℕ)
    (hS : ∀ y ≤ n, y - EZ.lv S y ≤ q - 1) :
    Fmk R pr n p (q - 1) a (L.map (gop (q - 1) q _ (skip_mono j)).op b) (EZ.lv S)
        (fun x => x - EZ.lv S x) =
      Fmk R pr n p q a b (EZ.lv S) (fun y => EZ.skp j (y - EZ.lv S y)) := by
  rw [Fmk_eq a _ (EZ.lv_mono S) (EZ.bmono S), map_map_gop]
  exact Fmk_eq_of a b _ (EZ.lv_mono S) _ ((skip_mono j).comp (EZ.bmono S)) (fun x _ => rfl)
    (fun x hx => by rw [min_eq_left (a := x - EZ.lv S x) (hS x hx)]; try rfl)

variable (R pr) in
/-- The shuffle map on the summand `C_p K ⊗ C_q L`, `a ⊗ b ↦ ezF a b`. -/
def ezPQ (n p q : ℕ) : (K.chainComplex (ModuleCat.of R R)).X p ⊗
    (L.chainComplex (ModuleCat.of R R)).X q ⟶ (M.chainComplex (ModuleCat.of R R)).X n :=
  MonoidalClosed.uncurry (Sigma.desc fun b : L _⦋q⦌ =>
    MonoidalClosed.curry ((ρ_ _).hom ≫ Sigma.desc fun a : K _⦋p⦌ => ezF R pr n p q a b))

variable (R pr) in
/-- The shuffle map in degree `n`. -/
def ezX (n : ℕ) : (HomologicalComplex.tensorObj (K.chainComplex (ModuleCat.of R R))
    (L.chainComplex (ModuleCat.of R R))).X n ⟶ (M.chainComplex (ModuleCat.of R R)).X n :=
  HomologicalComplex.mapBifunctorDesc fun p q _ => ezPQ R pr n p q

omit [CommRing R] in
/-- A map out of a tensor of free modules, on a pair of generators. -/
theorem sigma_uncurry {R : Type u} [CommRing R] {I J : Type u} {Z : ModuleCat.{u} R}
    (φ : I → J → (ModuleCat.of R R ⟶ Z)) (a : I) (b : J) :
    (Sigma.ι (fun _ : I => ModuleCat.of R R) a ⊗ₘ Sigma.ι (fun _ : J => ModuleCat.of R R) b) ≫
      MonoidalClosed.uncurry (Sigma.desc fun b => MonoidalClosed.curry
        ((ρ_ _).hom ≫ Sigma.desc fun a => φ a b)) = (ρ_ _).hom ≫ φ a b := by
  rw [tensorHom_def, Category.assoc, ← MonoidalClosed.uncurry_natural_left, Sigma.ι_desc,
    MonoidalClosed.uncurry_curry, ← Category.assoc]
  erw [rightUnitor_naturality]
  rw [Category.assoc, Sigma.ι_desc]

omit [CommRing R] in
/-- Maps out of a tensor of free modules agree if they do on pairs of generators. -/
theorem sigma_tensor_ext {R : Type u} [CommRing R] {I J : Type u} {Z : ModuleCat.{u} R}
    {f g : (∐ fun _ : I => ModuleCat.of R R) ⊗ (∐ fun _ : J => ModuleCat.of R R) ⟶ Z}
    (h : ∀ a b, (Sigma.ι (fun _ : I => ModuleCat.of R R) a ⊗ₘ
      Sigma.ι (fun _ : J => ModuleCat.of R R) b) ≫ f = (Sigma.ι _ a ⊗ₘ Sigma.ι _ b) ≫ g) :
    f = g := by
  apply MonoidalClosed.curry_injective
  refine Sigma.hom_ext _ _ fun b => ?_
  rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
  congr 1
  rw [← cancel_epi (ρ_ _).inv]
  refine Sigma.hom_ext _ _ fun a => ?_
  have e : ∀ φ : _ ⟶ Z, Sigma.ι (fun _ : I => ModuleCat.of R R) a ≫ (ρ_ _).inv ≫
      _ ◁ Sigma.ι (fun _ : J => ModuleCat.of R R) b ≫ φ =
      (ρ_ _).inv ≫ (Sigma.ι (fun _ : I => ModuleCat.of R R) a ⊗ₘ
        Sigma.ι (fun _ : J => ModuleCat.of R R) b) ≫ φ := fun φ => by
    rw [tensorHom_def]; simp only [← Category.assoc, rightUnitor_inv_naturality]
  rw [e f, e g, h]

/-- The shuffle map on an elementary tensor. -/
theorem T_ezX {n p q : ℕ} (h : p + q = n) (a : K _⦋p⦌) (b : L _⦋q⦌) :
    T R n a b ≫ ezX R pr n = ezF R pr n p q a b := by
  rw [T, HomologicalComplex.ιMapBifunctorOrZero_eq (K.chainComplex (ModuleCat.of R R))
    (L.chainComplex (ModuleCat.of R R)) _ _ _ _ _ h, Category.assoc, Category.assoc,
    ezX, HomologicalComplex.ι_mapBifunctorDesc, ezPQ]
  erw [sigma_uncurry (fun a b => ezF R pr n p q a b) a b]
  rw [show (ρ_ (ModuleCat.of R R)).hom = (λ_ (ModuleCat.of R R)).hom from
    (unitors_equal (C := ModuleCat.{u} R)).symm, Iso.inv_hom_id_assoc]

/-- Maps out of the tensor complex agree if they do on elementary tensors. -/
theorem tensorX_ext {n : ℕ} {Z : ModuleCat.{u} R}
    {f g : (HomologicalComplex.tensorObj (K.chainComplex (ModuleCat.of R R))
      (L.chainComplex (ModuleCat.of R R))).X n ⟶ Z}
    (h : ∀ p q (_ : p + q = n) (a : K _⦋p⦌) (b : L _⦋q⦌), T R n a b ≫ f = T R n a b ≫ g) :
    f = g := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  apply sigma_tensor_ext (I := K _⦋p⦌) (J := L _⦋q⦌)
  intro a b
  have := h p q hpq a b
  rw [T, HomologicalComplex.ιMapBifunctorOrZero_eq (K.chainComplex (ModuleCat.of R R))
    (L.chainComplex (ModuleCat.of R R)) _ _ _ _ _ hpq] at this
  simp only [Category.assoc] at this
  exact (cancel_epi _).1 this

variable (R pr) in
/-- The Eilenberg–Zilber shuffle map `C_*K ⊗ C_*L → C_*M`, `a ⊗ b ↦ ∑ ± (s_ν a, s_μ b)`. -/
def ezHom : HomologicalComplex.tensorObj (K.chainComplex (ModuleCat.of R R))
    (L.chainComplex (ModuleCat.of R R)) ⟶ M.chainComplex (ModuleCat.of R R) where
  f n := ezX R pr n
  comm' := by
    rintro i n (rfl : n + 1 = i)
    apply tensorX_ext
    intro p q hpq a b
    rw [← Category.assoc, T_ezX hpq, ezF_d hpr,
      EZ.shuffle_boundary n (Fmk_congr (pr := pr) a b) hpq,
      ← Category.assoc, T_D n a b hpq, Preadditive.add_comp, Preadditive.sum_comp,
      Preadditive.zsmul_comp, Preadditive.sum_comp]
    congr 1
    · by_cases hp : p = 0
      · rw [if_pos hp]; symm
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Preadditive.zsmul_comp, T_eq_zero _ _ _ (by omega), zero_comp, smul_zero]
      · rw [if_neg hp]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Preadditive.zsmul_comp, T_ezX (by omega), ezF]
        congr 1
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [Fmk_faceK a b j S fun y =>
          (EZ.lv_le_card S y).trans (Finset.mem_powersetCard.1 hS).2.le]
    · congr 1
      by_cases hq : q = 0
      · rw [if_pos hq]; symm
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Preadditive.zsmul_comp, T_eq_zero _ _ _ (by omega), zero_comp, smul_zero]
      · rw [if_neg hq]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Preadditive.zsmul_comp, T_ezX (by omega), ezF]
        congr 1
        refine Finset.sum_congr rfl fun S hS => ?_
        have hS' := Finset.mem_powersetCard.1 hS
        rw [Fmk_faceL a b j S fun y hy => by
          have := EZ.lv_le_add S hy
          rw [EZ.lv_of_subset hS'.1 le_rfl, hS'.2] at this
          omega]

end Shuffle

end ChainFactorization.EilenbergZilber

end

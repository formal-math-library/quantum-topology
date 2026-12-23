import Canon.AlgebraicTopology.Spectrum.Symmetric.StableEquivalence
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Elements
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Injective spectra and level equivalences

A morphism from a symmetric spectrum `X` to an injective one factors, up to homotopy, through each
level equivalence `p : X ⟶ Y`. Indeed `X` sits in a contractible spectrum, its cone, so that `X`
also sits in the product of `Y` and the cone, and this inclusion is a level equivalence.

## Main definitions

* `ComplementaryLemmas.SymmetricSmash.Cone.total`: the product of `Y` and the cone of `X`.

## Main results

* `ComplementaryLemmas.SymmetricSmash.exists_homotopy_comp`: the factorization up to homotopy.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open SSet.SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas.SymmetricSmash

namespace Cone

variable (X Y : SSet.SymmetricSpectrum.{u})

/-- The levels of the product of `Y` and the cone of `X`: a simplex is one of `Y`, with a simplex
of `X` for each vertex. -/
def level (n : ℕ) : SSet.{u} where
  obj k := (Y.X n).obj k × (Fin (k.unop.len + 1) → (X.X n).obj k)
  map θ := TypeCat.ofHom fun x =>
    ((Y.X n).map θ x.1, fun i => (X.X n).map θ (x.2 (θ.unop.toOrderHom i)))
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => by simp
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => by simp

/-- The product of `Y` and the cone of `X`, on simplices. -/
def elements : Elements.{u} where
  X := level X Y
  pt n k := (pt Y n k, fun _ => pt X n k)
  ac γ x := (mv γ x.1, fun i => mv γ (x.2 i))
  st x t := (st x.1 t, fun i => st (x.2 i) t)
  map_pt _ _ _ θ := Prod.ext (map_pt θ) (funext fun _ => map_pt θ)
  map_ac _ _ _ θ γ x := Prod.ext (map_mv γ θ x.1) (funext fun _ => map_mv γ θ _)
  map_st _ _ _ θ x t := Prod.ext (map_st θ x.1 t) (funext fun _ => map_st θ _ t)
  ac_one _ _ x := Prod.ext (mv_refl x.1) (funext fun i => mv_refl (x.2 i))
  ac_mul _ _ γ δ x := Prod.ext (mv_mv δ γ x.1).symm (funext fun _ => (mv_mv δ γ _).symm)
  ac_pt _ _ γ := Prod.ext (mv_pt γ) (funext fun _ => mv_pt γ)
  st_pt _ _ t := Prod.ext (st_pt t) (funext fun _ => st_pt t)
  st_boundary _ _ x _ ht := Prod.ext (st_boundary x.1 ht) (funext fun _ => st_boundary _ ht)
  st_ac _ _ γ x t := Prod.ext (st_mv γ x.1 t) (funext fun _ => st_mv γ _ t)
  st_st _ _ x s t := Prod.ext (st_st x.1 s t) (funext fun _ => st_st _ s t)

/-- The product of `Y` and the cone of `X`. -/
def total : SSet.SymmetricSpectrum.{u} :=
  (elements X Y).spectrum

/-- The inclusion of `Y` by the vertex of the cone. -/
def base : Y ⟶ total X Y :=
  homOf (fun n k y => (y, fun _ => pt X n k))
    (fun _ _ _ θ _ => Prod.ext rfl (funext fun _ => map_pt θ))
    (fun _ _ => rfl)
    (fun _ _ γ _ => Prod.ext rfl (funext fun _ => (mv_pt γ).symm))
    (fun _ _ _ t => Prod.ext rfl (funext fun _ => (st_pt t).symm))

variable {X Y}

/-- The inclusion of `X` by a morphism to `Y` and the cone. -/
def incl (p : X ⟶ Y) : X ⟶ total X Y :=
  homOf (fun n k x => ((Hom.app p n).app k x, fun _ => x))
    (fun n _ _ θ x => Prod.ext (map_app (Hom.app p n) θ x) rfl)
    (fun n k => Prod.ext (hom_pt p n k) rfl)
    (fun _ _ γ x => Prod.ext (hom_mv p γ x) rfl)
    (fun _ _ x t => Prod.ext (hom_st p x t) rfl)

/-- The contraction of the cone, on simplices: the vertices where `t` vanishes go to the base
point. -/
def shrink {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : ((total X Y).X n).obj k)
    (t : (Δ[1] : SSet.{u}).obj k) : ((total X Y).X n).obj k :=
  (x.1, fun i => if SSet.stdSimplex.asOrderHom t i = 0 then pt X n k else x.2 i)

/-- The simplicial operators commute with the contraction. -/
theorem map_shrink {n : ℕ} {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (x : ((total X Y).X n).obj k) (t : (Δ[1] : SSet.{u}).obj k) :
    ((total X Y).X n).map θ (shrink x t) =
      shrink (((total X Y).X n).map θ x) ((Δ[1] : SSet.{u}).map θ t) :=
  Prod.ext rfl (funext fun i => by
    change (X.X n).map θ (ite _ _ _) = ite _ _ _
    rw [apply_ite ((X.X n).map θ), map_pt]
    rfl)

/-- The permutations commute with the contraction. -/
theorem mv_shrink {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n))
    (x : ((total X Y).X n).obj k) (t : (Δ[1] : SSet.{u}).obj k) :
    shrink (mv γ x) t = mv γ (shrink x t) :=
  Prod.ext rfl (funext fun i => by
    change ite _ _ _ = mv γ (ite _ _ _)
    rw [apply_ite (mv γ), mv_pt]
    rfl)

/-- The structure maps commute with the contraction. -/
theorem st_shrink {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : ((total X Y).X n).obj k)
    (s t : (Δ[1] : SSet.{u}).obj k) : st (shrink x t) s = shrink (st x s) t :=
  Prod.ext rfl (funext fun i => by
    change st (ite _ _ _) s = ite _ _ _
    rw [apply_ite (st · s), st_pt]
    rfl)

/-- The contraction keeps the base points. -/
theorem shrink_pt (n : ℕ) {k : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj k) :
    shrink (pt (total X Y) n k) t = pt (total X Y) n k :=
  Prod.ext rfl (funext fun _ => ite_self _)

variable (X Y) in
/-- The contraction of the cone. -/
def contraction (n : ℕ) : (total X Y).X n ⊗ Δ[1] ⟶ (total X Y).X n where
  app _ := TypeCat.ofHom fun x => shrink x.1 x.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => (map_shrink θ x.1 x.2).symm

variable (X Y) in
/-- The projection to `Y`. -/
def proj (n : ℕ) : (total X Y).X n ⟶ Y.X n where
  app _ := TypeCat.ofHom fun x => x.1

variable (X Y) in
/-- The contraction starts at the vertex of the cone. -/
theorem ι₀_contraction (n : ℕ) :
    SSet.ι₀ ≫ contraction X Y n = proj X Y n ≫ Hom.app (base X Y) n := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact Prod.ext rfl (funext fun i => if_pos (c := (0 : Fin 2) = 0) (e := x.2 i) rfl)

variable (X Y) in
/-- The contraction ends at the identity. -/
theorem ι₁_contraction (n : ℕ) : SSet.ι₁ ≫ contraction X Y n = 𝟙 _ := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact Prod.ext rfl (funext fun i => if_neg (c := (1 : Fin 2) = 0) (t := pt X n k) one_ne_zero)

/-- A homotopy from its map on the cylinder. -/
def homotopyOf {K L : SSet.{u}} {f g : K ⟶ L} (h : K ⊗ Δ[1] ⟶ L) (h₀ : SSet.ι₀ ≫ h = f)
    (h₁ : SSet.ι₁ ≫ h = g) : SSet.Homotopy f g where
  h := h
  h₀ := h₀
  h₁ := h₁
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

variable (X Y) in
/-- The projection to `Y` is a weak equivalence. -/
theorem isWeakEquivalence_proj (n : ℕ) : HigherCat.IsWeakEquivalence (proj X Y n) :=
  HigherCat.isWeakEquivalence_of_homotopyInverse _ (Hom.app (base X Y) n)
    (HigherCat.HomotopyClass.mk_eq_of_homotopy
      (homotopyOf _ (ι₀_contraction X Y n) (ι₁_contraction X Y n))) rfl

/-- The inclusion of `X` is a weak equivalence on each level. -/
theorem isWeakEquivalence_incl (p : X ⟶ Y) (n : ℕ) (hp : SSet.IsWeakEquivalence (Hom.app p n)) :
    SSet.IsWeakEquivalence (Hom.app (incl p) n) := by
  rw [SSet.Ulift.isWeakEquivalence_iff_higherCat] at hp ⊢
  exact .of_comp_right (isWeakEquivalence_proj X Y n) hp

/-- The inclusion of `X` is injective on each level. -/
theorem mono_incl (p : X ⟶ Y) (n : ℕ) : Mono (Hom.app (incl p) n) := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rw [mono_iff_injective]
  exact fun x y h => congrFun (congrArg Prod.snd h) 0

end Cone

open Cone in
/-- A morphism to an injective symmetric spectrum factors, up to homotopy, through each level
equivalence. -/
theorem exists_homotopy_comp {X Y E : SSet.SymmetricSpectrum.{u}} (p : X ⟶ Y)
    (hp : ∀ n, SSet.IsWeakEquivalence (Hom.app p n)) (hE : IsInjective E) (a : X ⟶ E) :
    ∃ b : Y ⟶ E, Nonempty (Homotopy (p ≫ b) a) := by
  obtain ⟨c, rfl⟩ := hE (incl p) (mono_incl p) (fun n => isWeakEquivalence_incl p n (hp n)) a
  refine ⟨base X Y ≫ c, ⟨{
    app := fun n => homotopyOf (Hom.app (incl p) n ▷ Δ[1] ≫ contraction X Y n ≫ Hom.app c n) ?_ ?_
    base := fun n => ?_
    act := fun n γ => ?_
    σ := fun n => ?_ }⟩⟩
  · rw [SSet.ι₀_comp_assoc, reassoc_of% ι₀_contraction X Y n]
    rfl
  · rw [SSet.ι₁_comp_assoc, reassoc_of% ι₁_contraction X Y n]
    rfl
  · refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
    change (Hom.app c n).app k (shrink ((Hom.app (incl p) n).app k (pt X n k)) x.2) = pt E n k
    rw [hom_pt, shrink_pt, hom_pt]
  · refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
    change (Hom.app c n).app k (shrink ((Hom.app (incl p) n).app k (mv γ x.1)) x.2) =
      mv γ ((Hom.app c n).app k (shrink ((Hom.app (incl p) n).app k x.1) x.2))
    rw [hom_mv, mv_shrink, hom_mv]
  · refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
    change st ((Hom.app c n).app k (shrink ((Hom.app (incl p) n).app k x.1.1) x.1.2)) x.2 =
      (Hom.app c (n + 1)).app k (shrink ((Hom.app (incl p) (n + 1)).app k (st x.1.1 x.2)) x.1.2)
    rw [hom_st, ← st_shrink, hom_st]

end ComplementaryLemmas.SymmetricSmash

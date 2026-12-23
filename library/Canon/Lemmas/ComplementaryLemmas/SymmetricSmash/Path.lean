import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Cone
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Cotensor

/-!
# Paths in a symmetric spectrum

Homotopies of morphisms into a symmetric spectrum `E` are morphisms into the spectrum of paths in
`E`.

## Main definitions

* `ComplementaryLemmas.SymmetricSmash.pathSpectrum`

## Main statements

* `ComplementaryLemmas.SymmetricSmash.nonempty_homotopy_iff`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open SSet.SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas.SymmetricSmash

variable {X Y E E' : SSet.SymmetricSpectrum.{u}} {n : ℕ} {k k' : SimplexCategoryᵒᵖ}

/-- The degenerate simplices on a vertex of the interval. -/
def vertex (i : Fin 2) (k : SimplexCategoryᵒᵖ) : (Δ[1] : SSet.{u}).obj k :=
  (SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm i) : 𝟙_ SSet.{u} ⟶ Δ[1]).app k PUnit.unit

/-- The simplicial operators keep the vertices. -/
theorem map_vertex (i : Fin 2) (θ : k ⟶ k') : (Δ[1] : SSet.{u}).map θ (vertex i k) = vertex i k' :=
  map_app (SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm i) : 𝟙_ SSet.{u} ⟶ Δ[1]) θ PUnit.unit

variable (E) in
/-- The spectrum of paths. -/
abbrev pathSpectrum : SSet.SymmetricSpectrum.{u} :=
  cotensor 0 (⊥ : (Δ[1] : SSet.{u}).Subcomplex) E

/-- Nothing is added to a bijection by no letters. -/
theorem blk_zero {a b : ℕ} (e : Fin a ≃ Fin b) : blk e (Equiv.refl (Fin 0)) = e :=
  equiv_ext fun i => (blk_coe e (Equiv.refl (Fin 0)) i).trans
    (dif_pos (show (i : ℕ) < a from i.isLt))

/-- A letter that moves over no letters. -/
theorem turn_zero (m : ℕ) : turn m 0 = Equiv.refl (Fin (m + 1)) :=
  equiv_ext fun i => by
    have := i.isLt
    rw [turn_coe]
    simp only [Equiv.refl_apply]
    split_ifs <;> omega

/-- The values of a simplex of paths under a structure map. -/
theorem path_st (φ : ((pathSpectrum E).X n).obj k) (t s : (Δ[1] : SSet.{u}).obj k) :
    coval (st φ t) (𝟙 k) s = st (coval φ (𝟙 k) s) t :=
  (coval_st φ t s).trans ((congrArg (fun e => mv e (st (coval φ (𝟙 k) s) t)) (turn_zero n)).trans
    (mv_refl _))

/-- The values of a simplex of paths under a permutation. -/
theorem path_mv (φ : ((pathSpectrum E).X n).obj k) (γ : Equiv.Perm (Fin n))
    (s : (Δ[1] : SSet.{u}).obj k) : coval (mv γ φ) (𝟙 k) s = mv γ (coval φ (𝟙 k) s) :=
  congrArg (fun e => mv e (coval φ (𝟙 k) s)) (blk_zero γ)

variable (E) in
/-- The ends of paths. -/
def pathEnd (i : Fin 2) : pathSpectrum E ⟶ E :=
  homOf (fun _ k φ => coval φ (𝟙 k) (vertex i k))
    (fun _ {_ k'} θ φ => (map_coval φ θ _).trans (congrArg (coval _ (𝟙 k')) (map_vertex i θ)))
    (fun _ _ => rfl)
    (fun _ _ γ φ => path_mv φ γ _) (fun _ _ φ t => path_st φ t _)

/-- A homotopy, as a morphism to the spectrum of paths. -/
def toPath {f g : X ⟶ E} (H : Homotopy f g) : X ⟶ pathSpectrum E :=
  homOf (fun n _ x => Cofamily.mk (fun {k'} θ s => (H.app n).h.app k' ((X.X n).map θ x, s))
      (fun θ η s => (map_app (H.app n).h η _).trans (congrArg (fun z => (H.app n).h.app _
        (z, (Δ[1] : SSet.{u}).map η s)) (Functor.map_comp_apply (X.X n) θ η x).symm))
      (fun _ _ hs => hs.elim))
    (fun n _ _ η x => coval_ext fun _ θ s => congrArg (fun z => (H.app n).h.app _ (z, s))
      (Functor.map_comp_apply (X.X n) η θ x))
    (fun n _ => coval_ext fun k' θ s => (congrArg (fun z => (H.app n).h.app _ (z, s))
      (map_pt θ)).trans (app_eq (H.base n) k' (PUnit.unit, s)))
    (fun n _ γ x => coval_ext fun k' θ s => (congrArg (fun z => (H.app n).h.app _ (z, s))
      (map_mv γ θ x)).trans ((app_eq (H.act n γ) k' ((X.X n).map θ x, s)).trans
        (congrArg (fun e => mv e ((H.app n).h.app k' ((X.X n).map θ x, s))) (blk_zero γ).symm)))
    (fun n _ x t => coval_ext fun k' θ s => (congrArg (fun z => (H.app (n + 1)).h.app _ (z, s))
      (map_st θ x t)).trans ((app_eq (H.σ n) k' (((X.X n).map θ x, s),
        (Δ[1] : SSet.{u}).map θ t)).symm.trans ((mv_refl _).symm.trans
          (congrArg (fun e => mv e (st ((H.app n).h.app k' ((X.X n).map θ x, s))
            ((Δ[1] : SSet.{u}).map θ t))) (turn_zero n).symm))))

/-- Homotopies are the morphisms to the spectrum of paths. -/
theorem nonempty_homotopy_iff {f g : X ⟶ E} : Nonempty (Homotopy f g) ↔
    ∃ h : X ⟶ pathSpectrum E, h ≫ pathEnd E 0 = f ∧ h ≫ pathEnd E 1 = g := by
  constructor
  · rintro ⟨H⟩
    refine ⟨toPath H, hom_ext_app fun n k x => ?_, hom_ext_app fun n k x => ?_⟩
    · refine Eq.trans ?_ (app_eq (H.app n).h₀ k x)
      exact congrArg (fun z => (H.app n).h.app k (z, vertex 0 k)) (Functor.map_id_apply (X.X n) k x)
    · refine Eq.trans ?_ (app_eq (H.app n).h₁ k x)
      exact congrArg (fun z => (H.app n).h.app k (z, vertex 1 k)) (Functor.map_id_apply (X.X n) k x)
  · rintro ⟨h, rfl, rfl⟩
    let c (n : ℕ) : X.X n ⊗ Δ[1] ⟶ E.X n :=
      { app k := TypeCat.ofHom fun x => coval ((Hom.app h n).app k x.1) (𝟙 k) x.2
        naturality k k' θ := ConcreteCategory.hom_ext _ _ fun x => by
          refine ((map_coval ((Hom.app h n).app k x.1) θ x.2).trans ?_).symm
          exact congrArg (fun φ => coval φ (𝟙 k') ((Δ[1] : SSet.{u}).map θ x.2))
            (map_app (Hom.app h n) θ x.1) }
    exact ⟨{
      app n := Cone.homotopyOf (c n) rfl rfl
      base n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x =>
        congrArg (fun φ => coval φ (𝟙 k) x.2) (hom_pt h n k))
      act n γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x =>
        (congrArg (fun φ => coval φ (𝟙 k) x.2) (hom_mv h γ x.1)).trans
          (path_mv ((Hom.app h n).app k x.1) γ x.2))
      σ n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x =>
        ((congrArg (fun φ => coval φ (𝟙 k) x.1.2) (hom_st h x.1.1 x.2)).trans
          (path_st ((Hom.app h n).app k x.1.1) x.2 x.1.2)).symm) }⟩

end ComplementaryLemmas.SymmetricSmash

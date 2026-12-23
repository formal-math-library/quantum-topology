import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Semifree
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Weak equivalences into the smash product with a semifree symmetric spectrum

A subobject of a level of the smash product of `Y` with a semifree spectrum on `L` that consists of
the simplices `e · (y, l)` with `(y, l)` in given subobjects of the products `Y_m × L` includes by a
weak equivalence if these do.

## Main statements

* `ComplementaryLemmas.SymmetricSmash.Semifree.isWeakEquivalence_of_cells`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open SSet.SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas.SymmetricSmash

/-- The blocks of a block sum are determined by it. -/
theorem blk_injective {a b c d : ℕ} {e e' : Fin a ≃ Fin b} {f f' : Fin c ≃ Fin d}
    (h : blk e f = blk e' f') : e = e' ∧ f = f' := by
  constructor
  · refine Equiv.ext fun i => Fin.ext ?_
    have := congrArg (fun g => (g (i.castAdd c) : ℕ)) h
    simpa using this
  · refine Equiv.ext fun i => Fin.ext ?_
    have := congrArg (fun g => (g (i.natAdd a) : ℕ)) h
    simpa using this

/-- A monomorphism of simplicial sets is injective on simplices. -/
theorem injective_app {U T : SSet.{u}} (f : U ⟶ T) [Mono f] (k : SimplexCategoryᵒᵖ) :
    Function.Injective (f.app k) :=
  (CategoryTheory.mono_iff_injective _).1 inferInstance

/-- A map whose values are in the image of a monomorphism factors through it. -/
theorem exists_factor {S U T : SSet.{u}} (f : U ⟶ T) [Mono f] (c : S ⟶ T)
    (h : ∀ k s, ∃ x, f.app k x = c.app k s) : ∃ d : S ⟶ U, d ≫ f = c := by
  choose d hd using h
  exact ⟨{ app k := TypeCat.ofHom (d k)
           naturality k k' θ := ConcreteCategory.hom_ext _ _ fun s => injective_app f k' (by
            refine (hd k' _).trans ((map_app c θ s).symm.trans ?_)
            exact (congrArg _ (hd k s).symm).trans (map_app f θ _)) },
    NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ (hd k))⟩

namespace Semifree

variable {G : Type*} [Group G] {q : ℕ} {ρ : G →* Equiv.Perm (Fin q)}

/-- Bijections that differ by permutations of the two blocks. -/
def blockSetoid (ρ : G →* Equiv.Perm (Fin q)) (m n : ℕ) : Setoid (Fin (m + q) ≃ Fin n) where
  r e e' := ∃ (δ : Equiv.Perm (Fin m)) (g : G), e = (blk δ (ρ g)).trans e'
  iseqv :=
    { refl e := ⟨1, 1, by
        rw [map_one]
        exact (congrArg (fun f => f.trans e) (blk_refl m q)).symm⟩
      symm := by
        rintro e e' ⟨δ, g, rfl⟩
        refine ⟨δ⁻¹, g⁻¹, ?_⟩
        rw [← Equiv.trans_assoc, blk_trans, map_inv]
        refine (congrArg (fun f => f.trans e') ((congrArg₂ blk ?_ ?_).trans (blk_refl m q))).symm
        · exact mul_inv_cancel δ
        · exact mul_inv_cancel (ρ g)
      trans := by
        rintro e e' e'' ⟨δ, g, rfl⟩ ⟨δ', g', rfl⟩
        exact ⟨δ' * δ, g' * g, by rw [← Equiv.trans_assoc, blk_trans, map_mul]; rfl⟩ }

/-- Representatives of the bijections up to permutations of the two blocks, with the permutations
to the representatives. -/
theorem exists_representatives (hρ : Function.Injective ρ) (m n : ℕ) :
    ∃ (rep : (Fin (m + q) ≃ Fin n) → (Fin (m + q) ≃ Fin n))
      (δ : (Fin (m + q) ≃ Fin n) → Equiv.Perm (Fin m)) (g : (Fin (m + q) ≃ Fin n) → G),
      (∀ e, (blk (δ e) (ρ (g e))).trans (rep e) = e) ∧
      ∀ e δ' g', rep ((blk δ' (ρ g')).trans e) = rep e ∧
        δ ((blk δ' (ρ g')).trans e) = δ e * δ' ∧ g ((blk δ' (ρ g')).trans e) = g e * g' := by
  let s := blockSetoid ρ m n
  have h (e : Fin (m + q) ≃ Fin n) : ∃ (δ : Equiv.Perm (Fin m)) (g : G),
      e = (blk δ (ρ g)).trans (Quotient.mk s e).out :=
    s.symm (Quotient.mk_out (s := s) e)
  choose δ g hg using h
  refine ⟨fun e => (Quotient.mk s e).out, δ, g, fun e => (hg e).symm, fun e δ' g' => ?_⟩
  have h₁ : Quotient.mk s ((blk δ' (ρ g')).trans e) = Quotient.mk s e :=
    Quotient.sound ⟨δ', g', rfl⟩
  have h₂ := hg ((blk δ' (ρ g')).trans e)
  rw [h₁] at h₂
  have h₃ : blk (δ ((blk δ' (ρ g')).trans e)) (ρ (g ((blk δ' (ρ g')).trans e))) =
      blk (δ e * δ') (ρ (g e * g')) := by
    have h₄ := congrArg (fun f => f.trans (Quotient.mk s e).out.symm) h₂
    simp only [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at h₄
    rw [← h₄]
    have h₅ := congrArg (fun f => (blk δ' (ρ g')).trans (f.trans (Quotient.mk s e).out.symm)) (hg e)
    simp only [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at h₅
    rw [h₅, blk_trans, map_mul]
    rfl
  exact ⟨congrArg Quotient.out h₁, (blk_injective h₃).1, hρ (blk_injective h₃).2⟩

variable {Y : SSet.SymmetricSpectrum.{u}} {L : SSet.{u}} {τ : G →* Aut L}

variable (ρ τ) in
/-- The base point of a level. -/
def star (Y : SSet.SymmetricSpectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ) : (level ρ Y τ n).obj k :=
  Quot.mk _ .star

variable (ρ Y τ) in
/-- The simplices `e · (y, l)` for a fixed bijection `e`. -/
def cellHom {n m : ℕ} (e : Fin (m + q) ≃ Fin n) : Y.X m ⊗ L ⟶ level ρ Y τ n where
  app _ := TypeCat.ofHom fun x => cell ρ τ e x.1 x.2
  naturality _ _ _ := rfl

/-- A map out of a level, from its values on the simplices `e · (y, l)` for representatives `e` of
the bijections up to permutations of the two blocks. -/
theorem exists_desc (hρ : Function.Injective ρ) {n : ℕ} {P : SSet.{u}}
    (s : ∀ k, P.obj k) (hs : ∀ {k k'} (θ : k ⟶ k'), P.map θ (s k) = s k')
    (v : ∀ m, (Fin (m + q) ≃ Fin n) → (Y.X m ⊗ L ⟶ P))
    (hv : ∀ m e k (l : L.obj k), (v m e).app k (pt Y m k, l) = s k) :
    ∃ h : level ρ Y τ n ⟶ P, (∀ k, h.app k (star ρ τ Y n k) = s k) ∧
      ∀ m (e : Fin (m + q) ≃ Fin n) k (y : (Y.X m).obj k) (l : L.obj k),
        ∃ (e' : Fin (m + q) ≃ Fin n) (y' : (Y.X m).obj k) (l' : L.obj k),
          cell ρ τ e' y' l' = cell ρ τ e y l ∧
            h.app k (cell ρ τ e y l) = (v m e').app k (y', l') := by
  choose rep δ g h₁ h₂ using fun m => exists_representatives hρ m n
  let w (k : SimplexCategoryᵒᵖ) (c : Cell q Y L n k) : P.obj k :=
    c.casesOn (s k) fun m e y l => (v m (rep m e)).app k (mv (δ m e) y, (τ (g m e)).hom.app k l)
  have hw (k : SimplexCategoryᵒᵖ) (c c' : Cell q Y L n k) (h : Rel ρ Y τ n k c c') :
      w k c = w k c' := by
    cases h with
    | act m e δ' g' y l =>
      change (v m (rep m _)).app k (mv (δ m _) y, (τ (g m _)).hom.app k l) =
        (v m (rep m e)).app k (mv (δ m e) (mv δ' y), (τ (g m e)).hom.app k ((τ g').hom.app k l))
      rw [(h₂ m e δ' g').1, (h₂ m e δ' g').2.1, (h₂ m e δ' g').2.2, mv_mv, map_mul]
      rfl
    | base m e l =>
      change (v m (rep m e)).app k (mv (δ m e) (pt Y m k), _) = s k
      rw [mv_pt]
      exact hv _ _ _ _
  refine ⟨{ app k := TypeCat.ofHom (Quot.lift (w k) (hw k)), naturality := ?_ }, fun k => rfl,
    fun m e k y l => ⟨rep m e, mv (δ m e) y, (τ (g m e)).hom.app k l, ?_, rfl⟩⟩
  · intro k k' θ
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    induction x using Quot.ind with | mk a =>
    cases a with
    | star => exact (hs θ).symm
    | el m e y l =>
      refine Eq.trans ?_ (map_app (v m (rep m e)) θ _).symm
      refine congrArg ((v m (rep m e)).app k') (Prod.ext ?_ ?_)
      · exact (map_mv (δ m e) θ y).symm
      · exact (map_app (τ (g m e)).hom θ l).symm
  · rw [← cell_act, h₁]

/-- A subobject of a level that consists of the simplices `e · (y, l)` with `(y, l)` in given
subobjects of the products includes by a weak equivalence if these do. -/
theorem isWeakEquivalence_of_cells (hρ : Function.Injective ρ) {n : ℕ} {U : SSet.{u}}
    (f : U ⟶ level ρ Y τ n) [Mono f] (S : ∀ m, (Y.X m ⊗ L).Subcomplex)
    (hS : ∀ m, HigherCat.IsWeakEquivalence (S m).ι) (h₀ : ∀ k, ∃ x, f.app k x = star ρ τ Y n k)
    (h : ∀ {m k} (e : Fin (m + q) ≃ Fin n) (y : (Y.X m).obj k) (l : L.obj k),
      (∃ x, f.app k x = cell ρ τ e y l) ↔ (y, l) ∈ (S m).obj k) :
    HigherCat.IsWeakEquivalence f := by
  refine HigherCat.isWeakEquivalence_of_hasLiftingProperty_pre fun i _ W _ => ⟨fun {a b} sq => ?_⟩
  choose u hu using h₀
  have hd (m : ℕ) (e : Fin (m + q) ≃ Fin n) :
      ∃ d : (S m : SSet.{u}) ⟶ U, d ≫ f = (S m).ι ≫ cellHom ρ Y τ e :=
    exists_factor f _ fun k x => (h e _ _).2 x.2
  choose d hd using hd
  have hv (m : ℕ) (e : Fin (m + q) ≃ Fin n) : ∃ v : Y.X m ⊗ L ⟶ _, (S m).ι ≫ v = d m e ≫ a ∧
      v ≫ (MonoidalClosed.pre i).app W = cellHom ρ Y τ e ≫ b := by
    have := (hS m).hasLiftingProperty_pre i W
    have sq' : CommSq (d m e ≫ a) (S m).ι ((MonoidalClosed.pre i).app W) (cellHom ρ Y τ e ≫ b) :=
      ⟨by rw [Category.assoc, sq.w, ← Category.assoc, hd, Category.assoc]⟩
    exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
  choose v hv₁ hv₂ using hv
  have key {m k} (e : Fin (m + q) ≃ Fin n) (y : (Y.X m).obj k) (l : L.obj k) (x : U.obj k)
      (hx : f.app k x = cell ρ τ e y l) : (v m e).app k (y, l) = a.app k x := by
    have hy := (h e y l).1 ⟨x, hx⟩
    refine (app_eq (hv₁ m e) k ⟨(y, l), hy⟩).trans (congrArg (a.app k) (injective_app f k ?_))
    exact (app_eq (hd m e) k ⟨(y, l), hy⟩).trans hx.symm
  obtain ⟨w, hw₁, hw₂⟩ := exists_desc (Y := Y) (τ := τ) hρ (fun k => a.app k (u k))
    (fun {k k'} θ => (map_app a θ _).trans (congrArg (a.app k') (injective_app f k' (by
      refine (map_app f θ _).symm.trans ?_
      rw [hu, hu]
      rfl)))) v
    (fun m e k l => key e _ _ _ ((hu k).trans (Quot.sound (.base m e l)).symm))
  refine CommSq.HasLift.mk' { l := w, fac_left := ?_, fac_right := ?_ }
  · refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
    change w.app k (f.app k x) = a.app k x
    obtain ⟨c, hc⟩ := Quot.exists_rep (f.app k x)
    rw [← hc]
    cases c with
    | star => exact (hw₁ k).trans (congrArg (a.app k) (injective_app f k ((hu k).trans hc)))
    | el m e y l =>
      obtain ⟨e', y', l', h₁, h₂⟩ := hw₂ m e k y l
      exact h₂.trans (key e' y' l' x (hc.symm.trans h₁.symm))
  · refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
    change ((MonoidalClosed.pre i).app W).app k (w.app k x) = b.app k x
    induction x using Quot.ind with | mk c =>
    cases c with
    | star =>
      refine (congrArg _ (hw₁ k)).trans ((app_eq sq.w k (u k)).trans ?_)
      exact congrArg (b.app k) (hu k)
    | el m e y l =>
      obtain ⟨e', y', l', h₁, h₂⟩ := hw₂ m e k y l
      exact (congrArg _ h₂).trans ((app_eq (hv₂ m e') k (y', l')).trans (congrArg (b.app k) h₁))

end Semifree

end ComplementaryLemmas.SymmetricSmash

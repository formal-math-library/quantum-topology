import Canon.Lemmas.CategoryTheory.Monoidal.LatticeFunctor.Int
import Canon.Lemmas.CategoryTheory.Monoidal.LatticeFunctor.Prod
import Mathlib.Algebra.Group.Fin.Tuple
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Braided functors out of a lattice

A symmetric monoidal category sees a lattice only through a basis: a commutative family over a
finite free abelian group is the same as a choice, for each basis vector, of an invertible object
with trivial self-braiding. In functorial language, braided monoidal functors out of the discrete
category of a lattice are classified by their values on a basis, isomorphisms included.

* `CategoryTheory.MulFamily.exists_isComm_lattice`: existence.
* `CategoryTheory.MulFamily.existsUnique_equiv_lattice`: isomorphisms are determined by the basis.
* `CategoryTheory.exists_braidedFunctor_lattice`: existence for functors.
* `CategoryTheory.existsUnique_monoidalNatIso_lattice`: uniqueness for functors.
-/

open CategoryTheory MonoidalCategory

universe v u w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace MulFamily

/-- The family with every member the unit. -/
@[simps obj]
def unitFamily (A : Type w) [AddMonoid A] : MulFamily A C where
  obj _ := 𝟙_ C
  unitIso := Iso.refl _
  mulIso _ _ := λ_ _
  assoc _ _ _ := by
    simp only [eqToHom_refl, Category.comp_id]
    monoidal
  left_unit _ := by simp
  right_unit _ := by simp [unitors_equal]

/-- The family of units is commutative. -/
theorem isComm_unitFamily [BraidedCategory C] (A : Type w) [AddCommMonoid A] :
    (unitFamily (C := C) A).IsComm := fun _ _ => by
  simp [unitFamily, ← unitors_equal]

/-- Multiplication commutes with equalities of all three indices. -/
theorem mulTo_cast {A : Type w} [AddMonoid A] (F : MulFamily A C) {x y z a b s : A} (ha : x = a)
    (hb : y = b) (hs : z = s) (h : x + y = z) (h' : a + b = s) :
    (F.mulTo x y h).hom ≫ eqToHom (congrArg F.obj hs) =
      (eqToHom (congrArg F.obj ha) ⊗ₘ eqToHom (congrArg F.obj hb)) ≫ (F.mulTo a b h').hom := by
  subst ha hb hs; simp

/-- Pulling back along two inverse maps in turn changes nothing. -/
theorem comap_comap_equiv_app {A B : Type w} [AddMonoid A] [AddMonoid B] (F : MulFamily A C)
    (φ : A →+ B) (ψ : B →+ A) (h : ∀ a, ψ (φ a) = a) :
    ∃ e : ((F.comap ψ).comap φ).Equiv F, ∀ a, (e.app a).hom = eqToHom (congrArg F.obj (h a)) := by
  refine ⟨{ app := fun a => eqToIso (congrArg F.obj (h a)), unit := ?_, mul := ?_ }, fun a => rfl⟩
  · simp only [comap, Iso.trans_hom, eqToIso.hom, Category.assoc]
    erw [eqToHom_trans, eqToHom_trans, eqToHom_refl, Category.comp_id]
  · intro a b
    refine Eq.trans ?_ ((F.mulTo_cast (h a) (h b) (h (a + b))
      (by rw [← map_add, ← map_add]) rfl).trans (congrArg _ ?_))
    · exact congrArg (· ≫ _) (comap_mulTo ψ F (φ a) (φ b) (φ.map_add a b).symm)
    · exact congrArg Iso.hom (F.mulTo_rfl a b)

/-- The linear isomorphism splitting off the first coordinate. -/
def headTail (n : ℕ) : (Fin (n + 1) → ℤ) →+ ℤ × (Fin n → ℤ) where
  toFun f := (f 0, fun i => f i.succ)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The inverse of `headTail`. -/
def consHom (n : ℕ) : ℤ × (Fin n → ℤ) →+ (Fin (n + 1) → ℤ) where
  toFun p := Fin.cons p.1 p.2
  map_zero' := by ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp
  map_add' _ _ := by ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp

theorem consHom_headTail (n : ℕ) (f : Fin (n + 1) → ℤ) : consHom n (headTail n f) = f :=
  Fin.cons_self_tail f

theorem headTail_single_zero (n : ℕ) : headTail n (Pi.single 0 1) = (1, 0) :=
  Prod.ext (by simp [headTail]) (funext fun i => by simp [headTail])

theorem headTail_single_succ (n : ℕ) (i : Fin n) :
    headTail n (Pi.single i.succ 1) = (0, Pi.single i 1) :=
  Prod.ext (by simp [headTail, (Fin.succ_ne_zero i).symm])
    (funext fun j => by simp [headTail, Pi.single_apply])

/-- The standard vectors generate the standard lattice. -/
theorem closure_range_single (n : ℕ) :
    AddSubgroup.closure (Set.range fun i : Fin n => (Pi.single i 1 : Fin n → ℤ)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [show f = ∑ i, f i • (Pi.single i 1 : Fin n → ℤ) by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  exact sum_mem fun i _ => zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) _

variable [SymmetricCategory C]

/-- Invertible objects with trivial self-braiding are the basis values of a commutative family
over the standard lattice. -/
theorem exists_isComm_lattice {n : ℕ} (L L' : Fin n → C) (e : ∀ i, L' i ⊗ L i ≅ 𝟙_ C)
    (h : ∀ i, (β_ (L i) (L i)).hom = 𝟙 _) :
    ∃ F : MulFamily (Fin n → ℤ) C, F.IsComm ∧ ∀ i, Nonempty (F.obj (Pi.single i 1) ≅ L i) := by
  induction n with
  | zero => exact ⟨unitFamily _, isComm_unitFamily _, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨F₁, hF₁, ⟨i₁⟩⟩ := exists_isComm_int (e 0) (h 0)
    obtain ⟨F₂, hF₂, hi⟩ := ih (fun i => L i.succ) (fun i => L' i.succ) (fun i => e i.succ)
      (fun i => h i.succ)
    refine ⟨(F₁.prod F₂).comap (headTail n), (hF₁.prod hF₂).comap _, Fin.cases ?_ fun i => ?_⟩
    · exact ⟨eqToIso (congrArg (F₁.prod F₂).obj (headTail_single_zero n)) ≪≫
        MonoidalCategory.tensorIso i₁ F₂.unitIso.symm ≪≫ ρ_ _⟩
    · exact ⟨eqToIso (congrArg (F₁.prod F₂).obj (headTail_single_succ n i)) ≪≫
        MonoidalCategory.tensorIso F₁.unitIso.symm (hi i).some ≪≫ λ_ _⟩

/-- Commutative families over the standard lattice with isomorphic basis values are isomorphic,
uniquely so over the given isomorphisms. -/
theorem existsUnique_equiv_lattice {n : ℕ} {F G : MulFamily (Fin n → ℤ) C} (hF : F.IsComm)
    (hG : G.IsComm) (i : ∀ j, F.obj (Pi.single j 1) ≅ G.obj (Pi.single j 1)) :
    ∃! e : F.Equiv G, ∀ j, e.app (Pi.single j 1) = i j := by
  refine existsUnique_of_exists_of_unique ?_ fun e f he hf =>
    Equiv.ext_of_closure _ (closure_range_single n) ?_
  · induction n with
    | zero =>
      have hz : ∀ a : Fin 0 → ℤ, (0 : (Fin 0 → ℤ)) = a := fun a => funext fun j => j.elim0
      refine ⟨{ app := fun a => (eqToIso (congrArg F.obj (hz a))).symm ≪≫ F.unitIso.symm ≪≫
                  G.unitIso ≪≫ eqToIso (congrArg G.obj (hz a))
                unit := by simp
                mul := fun a b => ?_ }, fun j => j.elim0⟩
      suffices hmain : ∀ (s : Fin 0 → ℤ) (h : a + b = s),
          (F.mulTo a b h).hom ≫ (eqToHom (congrArg F.obj (hz s).symm) ≫ F.unitIso.inv ≫
              G.unitIso.hom ≫ eqToHom (congrArg G.obj (hz s))) =
            ((eqToHom (congrArg F.obj (hz a).symm) ≫ F.unitIso.inv ≫
              G.unitIso.hom ≫ eqToHom (congrArg G.obj (hz a))) ⊗ₘ
             (eqToHom (congrArg F.obj (hz b).symm) ≫ F.unitIso.inv ≫
              G.unitIso.hom ≫ eqToHom (congrArg G.obj (hz b)))) ≫ (G.mulTo a b h).hom by
        simpa [mulTo] using hmain _ rfl
      intro s h
      obtain rfl := hz a
      obtain rfl := hz b
      obtain rfl := hz s
      rw [← cancel_epi (F.unitIso.hom ▷ F.obj 0), reassoc_of% F.unit_mulTo 0 h,
        ← tensorHom_id F.unitIso.hom, tensorHom_comp_tensorHom_assoc]
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp, Iso.hom_inv_id_assoc]
      rw [tensorHom_def', Category.assoc, G.unit_mulTo 0 h, leftUnitor_naturality]
    | succ n ih =>
      have cast : ∀ {p q : Fin (n + 1) → ℤ} (hpq : p = q) (x : F.obj p ≅ G.obj p),
          ∃ y : F.obj q ≅ G.obj q, y.hom ≫ eqToHom (congrArg G.obj hpq.symm) =
            eqToHom (congrArg F.obj hpq.symm) ≫ x.hom := by
        intro p q hpq x; subst hpq; exact ⟨x, by simp⟩
      have h₀ : consHom n (1, 0) = Pi.single 0 1 :=
        (congrArg (consHom n) (headTail_single_zero n)).symm.trans (consHom_headTail n _)
      have hs : ∀ j : Fin n, consHom n (0, Pi.single j 1) = Pi.single j.succ 1 := fun j =>
        (congrArg (consHom n) (headTail_single_succ n j)).symm.trans (consHom_headTail n _)
      obtain ⟨y₀, hy₀⟩ := cast h₀.symm (i 0)
      obtain ⟨e₁, he₁, -⟩ := exists_equiv_int
        ((F.comap (consHom n)).comap (AddMonoidHom.inl ℤ (Fin n → ℤ)))
        ((G.comap (consHom n)).comap (AddMonoidHom.inl ℤ (Fin n → ℤ))) y₀
      choose y hy using fun j : Fin n => cast (hs j).symm (i j.succ)
      obtain ⟨e₂, he₂⟩ := ih ((hF.comap (consHom n)).comap (AddMonoidHom.inr ℤ (Fin n → ℤ)))
        ((hG.comap (consHom n)).comap (AddMonoidHom.inr ℤ (Fin n → ℤ))) y
      obtain ⟨e', hl, hr⟩ := IsComm.exists_equiv_prod (hF.comap (consHom n))
        (hG.comap (consHom n)) e₁ e₂
      obtain ⟨cF, hcF⟩ := F.comap_comap_equiv_app (headTail n) (consHom n) (consHom_headTail n)
      obtain ⟨cG, hcG⟩ := G.comap_comap_equiv_app (headTail n) (consHom n) (consHom_headTail n)
      refine ⟨(cF.symm.trans (e'.comap (headTail n))).trans cG, ?_⟩
      have main : ∀ (j : Fin (n + 1)) (p : ℤ × (Fin n → ℤ))
          (hp : headTail n (Pi.single j 1) = p) (hq : consHom n p = Pi.single j 1),
          (e'.app p).hom ≫ eqToHom (congrArg G.obj hq) =
            eqToHom (congrArg F.obj hq) ≫ (i j).hom →
          ((cF.symm.trans (e'.comap (headTail n))).trans cG).app (Pi.single j 1) = i j := by
        intro j p hp hq h
        subst hp
        ext
        simp only [Equiv.trans_app, Equiv.symm_app, Iso.trans_hom, Iso.symm_hom, hcG]
        erw [Category.assoc, Iso.inv_comp_eq, hcF]
        exact h
      refine Fin.cases ?_ (fun j => ?_)
      · refine main 0 (1, 0) (headTail_single_zero n) h₀ ?_
        rw [show e'.app (1, 0) = y₀ from (hl 1).trans he₁]
        exact hy₀
      · refine main j.succ (0, Pi.single j 1) (headTail_single_succ n j) (hs j) ?_
        rw [show e'.app (0, Pi.single j 1) = y j from (hr _).trans (he₂ j)]
        exact hy j
  · rintro _ ⟨j, rfl⟩
    exact (he j).trans (hf j).symm

end MulFamily

variable [SymmetricCategory C]

open MulFamily in
/-- Invertible objects with trivial self-braiding are the values on a basis of a braided functor
out of the discrete category of a lattice. -/
theorem exists_braidedFunctor_lattice {ι A : Type} [Fintype ι] [AddCommGroup A]
    (b : Module.Basis ι ℤ A) (L L' : ι → C) (e : ∀ i, L' i ⊗ L i ≅ 𝟙_ C)
    (h : ∀ i, (β_ (L i) (L i)).hom = 𝟙 _) :
    ∃ (Φ : Discrete (Multiplicative A) ⥤ C) (_ : Φ.Braided),
      ∀ i, Nonempty (Φ.obj ⟨Multiplicative.ofAdd (b i)⟩ ≅ L i) := by
  let σ := Fintype.equivFin ι
  obtain ⟨F, hF, hi⟩ := exists_isComm_lattice (fun j => L (σ.symm j)) (fun j => L' (σ.symm j))
    (fun j => e _) (fun j => h _)
  let φ : A →+ (Fin (Fintype.card ι) → ℤ) := (b.reindex σ).equivFun.toLinearMap.toAddMonoidHom
  refine ⟨(F.comap φ).functor, (hF.comap φ).braided, fun i => ?_⟩
  have hφ : φ (b i) = Pi.single (σ i) 1 := by
    funext j
    simp [φ, Finsupp.single_apply, Pi.single_apply, eq_comm]
  exact ⟨eqToIso (congrArg F.obj hφ) ≪≫ (hi (σ i)).some ≪≫
    eqToIso (congrArg L (σ.symm_apply_apply i))⟩

open MulFamily in
/-- A monoidal natural isomorphism between braided functors out of a lattice is freely determined
by its components at a basis. -/
theorem existsUnique_monoidalNatIso_lattice {n : ℕ}
    (Φ Ψ : Discrete (Multiplicative (Fin n → ℤ)) ⥤ C) [Φ.Braided] [Ψ.Braided]
    (i : ∀ j, Φ.obj ⟨Multiplicative.ofAdd (Pi.single j 1)⟩ ≅
      Ψ.obj ⟨Multiplicative.ofAdd (Pi.single j 1)⟩) :
    ∃! η : Φ ≅ Ψ, NatTrans.IsMonoidal η.hom ∧
      ∀ j, η.app ⟨Multiplicative.ofAdd (Pi.single j 1)⟩ = i j := by
  obtain ⟨e, he, huniq⟩ := existsUnique_equiv_lattice (isComm_ofFunctor Φ) (isComm_ofFunctor Ψ) i
  refine ⟨Discrete.natIso fun X => e.app X.as.toAdd,
    ⟨⟨e.unit, fun X Y => e.mul X.as.toAdd Y.as.toAdd⟩, fun j => he j⟩, fun η hη => ?_⟩
  let f : (ofFunctor Φ).Equiv (ofFunctor Ψ) :=
    { app := fun a => η.app ⟨Multiplicative.ofAdd a⟩
      unit := hη.1.unit
      mul := fun a b => hη.1.tensor ⟨Multiplicative.ofAdd a⟩ ⟨Multiplicative.ofAdd b⟩ }
  ext X
  exact congrArg (fun g : (ofFunctor Φ).Equiv (ofFunctor Ψ) => (g.app X.as.toAdd).hom)
    (huniq f hη.2)

end CategoryTheory

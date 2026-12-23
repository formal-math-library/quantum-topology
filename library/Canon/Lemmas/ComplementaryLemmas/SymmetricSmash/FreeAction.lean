import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Lifting

/-!
# Equivariant trivial fibrations are level trivial fibrations

A lifting problem without a group action is an equivariant one between simplicial sets with a free
action.

## Main statements

* `ComplementaryLemmas.SymmetricSmash.levelTrivialFibrations_of_equivariant`
-/

universe u

open CategoryTheory Simplicial
open SSet.SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas.SymmetricSmash

/-- The copies of a simplicial set, one for each permutation. -/
def copies (n : ℕ) (A : SSet.{u}) : SSet.{u} where
  obj k := Equiv.Perm (Fin n) × A.obj k
  map θ := TypeCat.ofHom fun x => (x.1, A.map θ x.2)

/-- The permutations of the copies. -/
def copiesHom (n : ℕ) (A : SSet.{u}) (γ : Equiv.Perm (Fin n)) : copies n A ⟶ copies n A where
  app _ := TypeCat.ofHom fun x => (γ * x.1, x.2)

/-- Maps out of the copies with the same values are equal. -/
theorem copies_hom_ext {n : ℕ} {A B : SSet.{u}} {f g : copies n A ⟶ B}
    (h : ∀ (k : SimplexCategoryᵒᵖ) (γ : Equiv.Perm (Fin n)) (a : A.obj k),
      f.app k (γ, a) = g.app k (γ, a)) : f = g :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => h k x.1 x.2)

/-- The action of the permutations on the copies. -/
def copiesAct (n : ℕ) (A : SSet.{u}) : Equiv.Perm (Fin n) →* Aut (copies n A) where
  toFun γ :=
    { hom := copiesHom n A γ
      inv := copiesHom n A γ⁻¹
      hom_inv_id := copies_hom_ext fun _ δ a => Prod.ext (inv_mul_cancel_left γ δ) (Eq.refl a)
      inv_hom_id := copies_hom_ext fun _ δ a => Prod.ext (mul_inv_cancel_left γ δ) (Eq.refl a) }
  map_one' := Iso.ext (copies_hom_ext fun _ δ a => Prod.ext (one_mul δ) (Eq.refl a))
  map_mul' γ δ := Iso.ext (copies_hom_ext fun _ ε a => Prod.ext (mul_assoc γ δ ε) (Eq.refl a))

/-- The equivariant map out of the copies. -/
def copiesDesc {n : ℕ} {A : SSet.{u}} {Z : SSet.SymmetricSpectrum.{u}} (f : A ⟶ Z.X n) :
    copies n A ⟶ Z.X n where
  app k := TypeCat.ofHom fun x => mv x.1 (f.app k x.2)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x =>
    ((map_mv x.1 θ _).trans (congrArg (mv x.1) (map_app f θ x.2))).symm

/-- The map of copies. -/
def copiesMap (n : ℕ) {A B : SSet.{u}} (i : A ⟶ B) : copies n A ⟶ copies n B where
  app k := TypeCat.ofHom fun x => (x.1, i.app k x.2)
  naturality k k' θ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨γ, a⟩ => ?_
    exact congrArg (Prod.mk γ) (map_app i θ a).symm

/-- Equivariant trivial fibrations are level trivial fibrations. -/
theorem levelTrivialFibrations_of_equivariant {Z Q : SSet.SymmetricSpectrum.{u}} {p : Z ⟶ Q}
    (hp : equivariantTrivialFibrations p) : levelTrivialFibrations p := by
  intro n A B i hi
  have hi : Mono i := hi
  refine ⟨fun {f g} sq => ?_⟩
  have : Mono (copiesMap n i) := by
    rw [NatTrans.mono_iff_mono_app]
    intro k
    rw [mono_iff_injective]
    have h := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app i).1 hi k)
    rintro ⟨γ, a⟩ ⟨δ, b⟩ e
    exact congrArg₂ Prod.mk (Prod.ext_iff.1 e).1 (h (Prod.ext_iff.1 e).2)
  obtain ⟨h, -, h₁, h₂⟩ := hp n (copiesAct n A) (copiesAct n B) (copiesMap n i) (copiesDesc f)
    (copiesDesc g) (fun γ => rfl) (fun γ => copies_hom_ext fun k δ a => (mv_mv δ γ _).symm)
    (fun γ => copies_hom_ext fun k δ a => (mv_mv δ γ _).symm)
    (copies_hom_ext fun k δ a => (hom_mv p δ _).trans (congrArg (mv δ) (app_eq sq.w k a)))
  let l : B ⟶ Z.X n :=
    { app k := TypeCat.ofHom fun b => h.app k (1, b)
      naturality k k' θ := ConcreteCategory.hom_ext _ _ fun b => (map_app h θ (1, b)).symm }
  refine CommSq.HasLift.mk' { l := l, fac_left := ?_, fac_right := ?_ }
  · refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun a => ?_)
    exact (app_eq h₁ k (1, a)).trans (mv_refl (f.app k a))
  · refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun b => ?_)
    exact (app_eq h₂ k (1, b)).trans (mv_refl (g.app k b))

end ComplementaryLemmas.SymmetricSmash

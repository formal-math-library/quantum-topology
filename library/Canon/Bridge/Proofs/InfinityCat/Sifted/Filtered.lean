import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.Bridge.Proofs.InfinityCat.Sifted.SliceCriterion
import Canon.Lemmas.SSet.CoconeSpaceAltSlice
import Canon.Lemmas.SSet.FilteredContractible

/-!
# Filtered quasicategories are sifted

Let `S` be a quasicategory in which every finite diagram has a cocone. A finite diagram of cocones
under two objects `a` and `b` has its legs in a finite simplicial subset `A` of `S`; a cocone
`H` on `A` joins it in two steps to a constant cocone with vertex the cone point of `H`: first
the objects move along `H` and their legs to the diagonals of the squares that `H` spans on
them, then these diagonals come from the legs of `a` and `b` in `H`.  So the cocones under `a`
and `b` are weakly contractible and the slice criterion applies.

See more: Lurie, *Higher topos theory*, Example 5.5.8.3.

## Main results

* `InfinityCat.isSifted_of_finite_cocone`
* `InfinityCat.isSifted_of_isCardinalFiltered`
-/

universe w u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open CartesianMonoidalCategory (fst snd lift)

namespace SSet

variable {S P : SSet.{u}}

/-- A weak equivalence to the point for path components is one for chains of homotopies. -/
theorem isWeakEquivalence_toPt_of_isContractible {X : SSet.{u}} (h : IsContractible X) :
    Canon.IsWeakEquivalence (toPt_o X) := by
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).2 fun L hL => ?_
  have := hL
  refine ⟨fun c c' e => ?_, fun c => ?_⟩
  · obtain ⟨f, rfl⟩ := HigherCat.HomotopyClass.mk_surjective c
    obtain ⟨g, rfl⟩ := HigherCat.HomotopyClass.mk_surjective c'
    rw [HigherCat.HomotopyClass.precomp_mk, HigherCat.HomotopyClass.precomp_mk] at e
    refine HigherCat.HomotopyClass.mk_eq_mk_iff.2 ((h L).2 _ _ ?_)
    rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from X) (toPt_o X)]
    exact HigherCat.HomotopyClass.mk_eq_mk_iff.1 e
  · obtain ⟨f, rfl⟩ := HigherCat.HomotopyClass.mk_surjective c
    obtain ⟨k, hk⟩ := (h L).1 f
    rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from X) (toPt_o X)] at hk
    exact ⟨HigherCat.HomotopyClass.mk k, (HigherCat.HomotopyClass.precomp_mk _ _).trans
      (HigherCat.HomotopyClass.mk_eq_mk_iff.2 hk)⟩

namespace baseChange

variable (a b : (Δ[0] : SSet.{u}) ⟶ S)

/-- The cocones under two vertices given by two families with the same cone points. -/
noncomputable def toBoth (φa : P ⟶ coconeSpace_o a) (φb : P ⟶ coconeSpace_o b)
    (h : φb ≫ coconeSpace_o.apex b = φa ≫ coconeSpace_o.apex a) :
    P ⟶ (both a b (𝟙 S) : SSet.{u}) :=
  Subcomplex.lift (lift (Subcomplex.lift (lift (φb ≫ coconeSpace_o.apex b) φb) (by
      rintro m - ⟨z, rfl⟩
      rfl)) φa) (by
    rintro m - ⟨z, rfl⟩
    exact app_apply_eq_of_eq h m z)

/-- A map to the cocones under two vertices is a pair of families of cocones. -/
theorem eq_toBoth (s : P ⟶ (both a b (𝟙 S) : SSet.{u})) :
    ∃ φa φb h, s = toBoth a b φa φb h := by
  refine ⟨s ≫ (both a b (𝟙 S)).ι ≫ snd _ _,
    s ≫ (both a b (𝟙 S)).ι ≫ fst _ _ ≫ (complex (coconeSpace_o.apex b) (𝟙 S)).ι ≫ snd _ _,
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z =>
      (by exact (s.app m z).1.1.2.symm.trans (s.app m z).2), ?_⟩
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine Subtype.ext (Prod.ext ?_ ?_)
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (s.app m z).1.1.2
    · rfl
  · rfl

/-- Pairs of families are equal when their cone points and cylinders are. -/
theorem toBoth_ext {φa φa' : P ⟶ coconeSpace_o a} {φb φb' : P ⟶ coconeSpace_o b} {h h'}
    (ha : φa = φa') (hb : φb = φb') : toBoth a b φa φb h = toBoth a b φa' φb' h' := by
  subst ha hb
  rfl

/-- Restricting a pair of families. -/
theorem comp_toBoth {P' : SSet.{u}} (f : P' ⟶ P) (φa : P ⟶ coconeSpace_o a)
    (φb : P ⟶ coconeSpace_o b) (h) :
    f ≫ toBoth a b φa φb h = toBoth a b (f ≫ φa) (f ≫ φb) (by simp [h]) :=
  rfl

end baseChange

/-- The two vertices of the interval are absorbed by the smaller-of-two map. -/
theorem intervalMin_app (m : SimplexCategoryᵒᵖ) (s t : (Δ[1] : SSet.{u}).obj m) :
    ((∀ i, stdSimplex.asOrderHom s i = 0) → Canon.intervalMin.app m (s, t) = s) ∧
    ((∀ i, stdSimplex.asOrderHom t i = 0) → Canon.intervalMin.app m (s, t) = t) ∧
    ((∀ i, stdSimplex.asOrderHom t i = 1) → Canon.intervalMin.app m (s, t) = s) ∧
    ((∀ i, stdSimplex.asOrderHom s i = 1) → Canon.intervalMin.app m (s, t) = t) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => ?_)))
  · show stdSimplex.asOrderHom s i ⊓ stdSimplex.asOrderHom t i = stdSimplex.asOrderHom s i
    rw [h i]; exact bot_inf_eq _
  · show stdSimplex.asOrderHom s i ⊓ stdSimplex.asOrderHom t i = stdSimplex.asOrderHom t i
    rw [h i]; exact inf_bot_eq _
  · show stdSimplex.asOrderHom s i ⊓ stdSimplex.asOrderHom t i = stdSimplex.asOrderHom s i
    rw [h i]; exact inf_top_eq _
  · show stdSimplex.asOrderHom s i ⊓ stdSimplex.asOrderHom t i = stdSimplex.asOrderHom t i
    rw [h i]; exact top_inf_eq _

/-- A family of cocones under `a` with legs in `A` and a cocone `H` on `A` with cone point `z`
give two families over the interval: one along `H`, which ends at the diagonals, and one with
cone point `z` from the leg of `a` to the diagonals. -/
theorem exists_two_steps {A : S.Subcomplex} {H : (A : SSet.{u}) ⊗ Δ[1] ⟶ S} {z : S _⦋0⦌}
    (h₀ : ι₀ ≫ H = A.ι) (h₁ : ι₁ ≫ H = const z) (a : (Δ[0] : SSet.{u}) ⟶ S)
    (φ : P ⟶ coconeSpace_o a) (a' : (Δ[0] : SSet.{u}) ⟶ (A : SSet.{u})) (ha : a' ≫ A.ι = a)
    (g : P ⟶ (A : SSet.{u})) (hg : g ≫ A.ι = φ ≫ coconeSpace_o.apex a)
    (α : ((Δ[0] : SSet.{u}) ⊗ P) ⊗ Δ[1] ⟶ (A : SSet.{u}))
    (hα : α ≫ A.ι = coconeSpace_o.cylinderOf φ) :
    ∃ (k₁ k₂ : P ⊗ Δ[1] ⟶ coconeSpace_o a) (v : (coconeSpace_o a) _⦋0⦌),
      ι₀ ≫ k₁ = φ ∧ ι₁ ≫ k₁ = ι₁ ≫ k₂ ∧ ι₀ ≫ k₂ = const v ∧
      k₁ ≫ coconeSpace_o.apex a = g ▷ Δ[1] ≫ H ∧ k₂ ≫ coconeSpace_o.apex a = const z ∧
      (coconeSpace_o.apex a).app _ v = z := by
  let p : ((Δ[0] : SSet.{u}) ⊗ (P ⊗ Δ[1])) ⊗ Δ[1] ⟶ (Δ[0] : SSet.{u}) ⊗ P :=
    fst _ _ ≫ lift (fst _ _) (snd _ _ ≫ fst _ _)
  let r : ((Δ[0] : SSet.{u}) ⊗ (P ⊗ Δ[1])) ⊗ Δ[1] ⟶ Δ[1] := fst _ _ ≫ snd _ _ ≫ snd _ _
  let μ := lift r (snd _ _) ≫ Canon.intervalMin
  let G₁ := lift (lift p (snd _ _) ≫ α) μ ≫ H
  let G₂ := lift (lift p μ ≫ α) (snd _ _) ≫ H
  have α₀ : ι₀ ≫ α = fst _ _ ≫ a' := (cancel_mono A.ι).1 (by
    rw [Category.assoc, hα, coconeSpace_o.ι₀_cylinderOf, Category.assoc, ha])
  have α₁ : ι₁ ≫ α = snd _ _ ≫ g := (cancel_mono A.ι).1 (by
    rw [Category.assoc, hα, coconeSpace_o.ι₁_cylinderOf, Category.assoc, hg])
  -- values of `α` and `H` at the ends
  have αend₀ : ∀ m (x : ((Δ[0] : SSet.{u}) ⊗ P).obj m) (t : (Δ[1] : SSet.{u}).obj m),
      (∀ i, stdSimplex.asOrderHom t i = 0) → α.app m (x, t) = a'.app m x.1 := fun m x t ht =>
    (app_end_zero α x ht).trans (app_apply_eq_of_eq α₀ m x)
  have αend₁ : ∀ m (x : ((Δ[0] : SSet.{u}) ⊗ P).obj m) (t : (Δ[1] : SSet.{u}).obj m),
      (∀ i, stdSimplex.asOrderHom t i = 1) → α.app m (x, t) = g.app m x.2 := fun m x t ht =>
    (app_end_one α x ht).trans (app_apply_eq_of_eq α₁ m x)
  have Hend₀ : ∀ m (x : (A : SSet.{u}).obj m) (t : (Δ[1] : SSet.{u}).obj m),
      (∀ i, stdSimplex.asOrderHom t i = 0) → H.app m (x, t) = x.1 := fun m x t ht =>
    (app_end_zero H x ht).trans (app_apply_eq_of_eq h₀ m x)
  have Hend₁ : ∀ m (x : (A : SSet.{u}).obj m) (t : (Δ[1] : SSet.{u}).obj m),
      (∀ i, stdSimplex.asOrderHom t i = 1) →
        H.app m (x, t) = (const z : (A : SSet.{u}) ⟶ S).app m x := fun m x t ht =>
    (app_end_one H x ht).trans (app_apply_eq_of_eq h₁ m x)
  -- `α` does not see the smaller-of-two with an end `1`
  have αmin : ∀ m (x : ((Δ[0] : SSet.{u}) ⊗ P).obj m) (s t : (Δ[1] : SSet.{u}).obj m),
      (∀ i, stdSimplex.asOrderHom s i = 1) →
        α.app m (x, t) = α.app m (x, Canon.intervalMin.app m (s, t)) := fun m x s t hs => by
    rw [(intervalMin_app m s t).2.2.2 hs]
  have G₁₀ : ι₀ ≫ G₁ = fst _ _ ≫ a := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine (Hend₀ m _ _ fun i => ?_).trans ?_
    · exact (congrArg (fun s => stdSimplex.asOrderHom s i)
        ((intervalMin_app m _ _).2.1 fun _ => rfl)).trans rfl
    · exact (congrArg Subtype.val (αend₀ m (x.1, x.2.1) _ fun _ => rfl)).trans
        (app_apply_eq_of_eq ha m x.1)
  have G₁₁ : ι₁ ≫ G₁ = snd _ _ ≫ g ▷ Δ[1] ≫ H := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg (H.app m) (Prod.ext (αend₁ m (x.1, x.2.1) _ fun _ => rfl)
      ((intervalMin_app m _ _).2.2.1 fun _ => rfl))
  have G₂₀ : ι₀ ≫ G₂ = fst _ _ ≫ a := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine (Hend₀ m _ _ fun _ => rfl).trans ?_
    refine (congrArg Subtype.val (αend₀ m (x.1, x.2.1) _ fun i => ?_)).trans
      (app_apply_eq_of_eq ha m x.1)
    exact (congrArg (fun s => stdSimplex.asOrderHom s i)
      ((intervalMin_app m _ _).2.1 fun _ => rfl)).trans rfl
  have G₂₁ : ι₁ ≫ G₂ = snd _ _ ≫ const z := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact Hend₁ m _ _ fun _ => rfl
  let v : (coconeSpace_o a) _⦋0⦌ := yonedaEquiv (coconeSpace_o.ofCylinder (W := Δ[0]) (const z)
    (fst _ _ ▷ Δ[1] ≫ (a' ▷ Δ[1]) ≫ H)
    (by rw [ι₀_comp_assoc, ι₀_comp_assoc, h₀, ha])
    (by rw [ι₁_comp_assoc, ι₁_comp_assoc, h₁, comp_const, comp_const, comp_const]))
  refine ⟨coconeSpace_o.ofCylinder _ G₁ G₁₀ G₁₁, coconeSpace_o.ofCylinder _ G₂ G₂₀ G₂₁, v,
    ?_, ?_, ?_, rfl, rfl, ?_⟩
  · refine coconeSpace_o.hom_ext_cylinderOf ?_ ?_
    · rw [Category.assoc, coconeSpace_o.ofCylinder_apex, ι₀_comp_assoc, h₀, hg]
    · rw [coconeSpace_o.cylinderOf_comp, coconeSpace_o.cylinderOf_ofCylinder, ← hα]
      refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
      refine (Hend₀ m _ _ fun i => ?_).trans rfl
      exact (congrArg (fun s => stdSimplex.asOrderHom s i)
        ((intervalMin_app m _ _).1 fun _ => rfl)).trans rfl
  · refine coconeSpace_o.hom_ext_cylinderOf ?_ ?_
    · rw [Category.assoc, Category.assoc, coconeSpace_o.ofCylinder_apex,
        coconeSpace_o.ofCylinder_apex, ι₁_comp_assoc, h₁, comp_const, comp_const]
    · rw [coconeSpace_o.cylinderOf_comp, coconeSpace_o.cylinderOf_comp,
        coconeSpace_o.cylinderOf_ofCylinder, coconeSpace_o.cylinderOf_ofCylinder]
      refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
      refine congrArg (H.app m) (Prod.ext ?_ ((intervalMin_app m _ _).2.2.2 fun _ => rfl))
      exact αmin m x.1 _ x.2 fun _ => rfl
  · have e : (const v : P ⟶ coconeSpace_o a) = toPt_o P ≫ yonedaEquiv.symm v :=
      by rw [yonedaEquiv_symm_zero, comp_const]
    rw [e, Equiv.symm_apply_apply]
    refine coconeSpace_o.hom_ext_cylinderOf ?_ ?_
    · rw [Category.assoc, Category.assoc, coconeSpace_o.ofCylinder_apex,
        coconeSpace_o.ofCylinder_apex, comp_const, comp_const]
    · rw [coconeSpace_o.cylinderOf_comp, coconeSpace_o.cylinderOf_comp,
        coconeSpace_o.cylinderOf_ofCylinder, coconeSpace_o.cylinderOf_ofCylinder]
      refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
      refine congrArg (H.app m) (Prod.ext ?_ rfl)
      refine αend₀ m (x.1.1, x.1.2) _ fun i => ?_
      exact (congrArg (fun s => stdSimplex.asOrderHom s i)
        ((intervalMin_app m _ _).1 fun _ => rfl)).trans rfl
  · exact InitialVertex.const_app_zero z (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) : (Δ[0] : SSet.{u}) _⦋0⦌)

/-- If every finite diagram in a quasicategory has a cocone, the cocones under two vertices are
weakly contractible. -/
theorem isWeakEquivalence_toPt_both_of_finite_cocone
    (hS : ∀ (A : SSet.{u}) [A.Finite] (p : A ⟶ S), ∃ (z : S _⦋0⦌) (H : A ⊗ Δ[1] ⟶ S),
      ι₀ ≫ H = p ∧ ι₁ ≫ H = const z) (a b : (Δ[0] : SSet.{u}) ⟶ S) :
    Canon.IsWeakEquivalence (toPt_o (baseChange.both a b (𝟙 S) : SSet.{u})) := by
  refine isWeakEquivalence_toPt_of_isContractible
    (isContractible_of_finite_eqvGen_homotopy fun P _ s => ?_)
  obtain ⟨φa, φb, hφ, rfl⟩ := baseChange.eq_toBoth a b s
  let A : S.Subcomplex := ⨆ i : ULift.{u} Bool × Bool,
    bif i.2 then Subcomplex.range (bif i.1.down then a else b)
    else Subcomplex.range (bif i.1.down then coconeSpace_o.cylinderOf φa
      else coconeSpace_o.cylinderOf φb)
  have : SSet.Finite (A : SSet.{u}) := by
    refine (finite_iSup_iff _).2 ?_
    rintro ⟨⟨_ | _⟩, _ | _⟩ <;> dsimp <;> infer_instance
  have hle := fun i : ULift.{u} Bool × Bool =>
    le_iSup (fun i : ULift.{u} Bool × Bool =>
      bif i.2 then Subcomplex.range (bif i.1.down then a else b)
      else Subcomplex.range (bif i.1.down then coconeSpace_o.cylinderOf φa
        else coconeSpace_o.cylinderOf φb)) i
  obtain ⟨z, H, h₀, h₁⟩ := hS (A : SSet.{u}) A.ι
  let α := Subcomplex.toRange (coconeSpace_o.cylinderOf φa) ≫
    Subcomplex.homOfLE (hle (⟨true⟩, false))
  let β := Subcomplex.toRange (coconeSpace_o.cylinderOf φb) ≫
    Subcomplex.homOfLE (hle (⟨false⟩, false))
  let a' := Subcomplex.toRange a ≫ Subcomplex.homOfLE (hle (⟨true⟩, true))
  let b' := Subcomplex.toRange b ≫ Subcomplex.homOfLE (hle (⟨false⟩, true))
  let g : P ⟶ (A : SSet.{u}) := lift (toPt_o P) (𝟙 P) ≫ ι₁ ≫ α
  have hga : g ≫ A.ι = φa ≫ coconeSpace_o.apex a := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact app_apply_eq_of_eq (coconeSpace_o.ι₁_cylinderOf φa) m
      ((toPt_o P).app m x, x)
  obtain ⟨k₁, k₂, va, e₀, e₁, e₂, p₁, p₂, p₃⟩ :=
    exists_two_steps h₀ h₁ a φa a' rfl g hga α rfl
  obtain ⟨l₁, l₂, vb, f₀, f₁, f₂, q₁, q₂, q₃⟩ :=
    exists_two_steps h₀ h₁ b φb b' rfl g (hga.trans hφ.symm) β rfl
  let s₁ := baseChange.toBoth a b k₁ l₁ (q₁.trans p₁.symm)
  let s₂ := baseChange.toBoth a b k₂ l₂ (q₂.trans p₂.symm)
  let v : (baseChange.both a b (𝟙 S) : SSet.{u}) _⦋0⦌ := ⟨(⟨(z, vb), q₃.symm⟩, va), p₃.symm⟩
  have hv : ι₀ ≫ s₂ = const v := by
    rw [baseChange.comp_toBoth]
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x =>
      Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_)
    · refine (app_apply_eq_of_eq ((Category.assoc _ _ _).trans (by rw [q₂, comp_const])) m x :
        ((ι₀ ≫ l₂) ≫ coconeSpace_o.apex b).app m x = (const z : P ⟶ S).app m x)
    · exact app_apply_eq_of_eq f₂ m x
    · exact app_apply_eq_of_eq e₂ m x
  have hom : ∀ (W : SSet.{u}) (K : P ⊗ Δ[1] ⟶ W), Relation.EqvGen
      (fun x y : P ⟶ W => Nonempty (SSet.Homotopy x y)) (ι₀ ≫ K) (ι₁ ≫ K) := fun W K =>
    .rel _ _ ⟨SSet.RelativeMorphism.Homotopy.mk K rfl rfl
      (by ext k ⟨⟨x, hx⟩, _⟩; exact False.elim hx)⟩
  refine ⟨v, .trans _ (ι₁ ≫ s₁) _ ?_ ?_⟩
  · have e : baseChange.toBoth a b φa φb hφ = ι₀ ≫ s₁ := by
      rw [baseChange.comp_toBoth]
      exact baseChange.toBoth_ext a b e₀.symm f₀.symm
    rw [e]
    exact hom _ s₁
  · have e : ι₁ ≫ s₁ = ι₁ ≫ s₂ := by
      rw [baseChange.comp_toBoth, baseChange.comp_toBoth]
      exact baseChange.toBoth_ext a b e₁ f₁
    rw [e, ← hv]
    exact .symm _ _ (hom _ s₂)

end SSet

namespace InfinityCat

/-- A quasicategory in which every finite diagram has a cocone is sifted. -/
theorem isSifted_of_finite_cocone {S : SSet.{u}} [SSet.Quasicategory S]
    (hS : ∀ (A : SSet.{u}) [A.Finite] (p : A ⟶ S), ∃ (z : S _⦋0⦌) (H : A ⊗ Δ[1] ⟶ S),
      ι₀ ≫ H = p ∧ ι₁ ≫ H = const z) : IsSifted S := by
  obtain ⟨z, -⟩ := hS _ (Subcomplex.isInitialBot.to S :
    ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ S)
  exact isSifted_of_isWeakEquivalence_both ⟨z⟩
    (SSet.isWeakEquivalence_toPt_both_of_finite_cocone hS)

/-- A filtered quasicategory is sifted. -/
theorem isSifted_of_isCardinalFiltered {κ : Cardinal.{w}} (hκ : κ.IsRegular) {S : SSet.{u}}
    (hS : SSet.IsCardinalFiltered.{w} κ S) : IsSifted S := by
  have := hS.1
  refine isSifted_of_finite_cocone fun A _ p => ?_
  have : _root_.Finite (Σ n : ℕ, A.nonDegenerate n) :=
    _root_.Finite.of_surjective
      (fun x : A.N => (⟨x.dim, x.simplex, x.nonDegenerate⟩ : Σ n : ℕ, A.nonDegenerate n))
      fun q => ⟨SSet.N.mk q.2.1 q.2.2, rfl⟩
  obtain ⟨c⟩ := hS.2 A p ((Cardinal.lift_lt_aleph0.2 (Cardinal.lt_aleph0_of_finite _)).trans_le
    (Cardinal.aleph0_le_lift.2 hκ.aleph0_le))
  exact ⟨SSet.coconeApex c, SSet.coconeCylinder c, SSet.ι₀_coconeCylinder c,
    SSet.ι₁_coconeCylinder c⟩

end InfinityCat

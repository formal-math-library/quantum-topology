/-
Morphisms of elements moved along paths and then mapped.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ElementPairs

/-!
# Moves followed by maps

A map of values carries a morphism of elements, moved along a path of its base, to a second
morphism. Such statements compose as the paths do, pass to pairs componentwise and determine the
map up to homotopy of the path.

* `DiskFunctor.Elements.move_lift_trans`, `move_lift_const_comp`, `move_lift_inv`,
  `move_lift_precomp`: their calculus; `eq_of_move_lift`: the map is determined.
* `DiskFunctor.Pairing.move_toAlong`: pairs componentwise.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe v u vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P}

namespace Elements

variable {W W' : F.Elements} {X : {D : C // P D}} {a b c : F.obj X} {n : W ⟶ ⟨X, a⟩}
  {n' : W ⟶ ⟨X, b⟩} {n'' : W ⟶ ⟨X, c⟩} {φ : a ⟶ b} {ψ : b ⟶ c}

/-- Moves followed by maps compose as the paths do. -/
theorem move_lift_trans (γ : Path (Hom.base (Y := ⟨X, a⟩) n) (Hom.base (Y := ⟨X, b⟩) n'))
    (δ : Path (Hom.base (Y := ⟨X, b⟩) n') (Hom.base (Y := ⟨X, c⟩) n''))
    (h : move n γ ≫ lift φ = n') (h' : move n' δ ≫ lift ψ = n'') :
    move n (γ.trans δ) ≫ lift (φ ≫ ψ) = n'' := by
  refine (congrArg (_ ≫ ·) (lift_comp_lift φ ψ).symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun x => x ≫ lift ψ) ?_).trans h'))
  refine (congrArg (· ≫ _) (move_trans n γ δ).symm).trans
    ((move_comp (move n γ) (lift φ) δ).trans
    (move_ext h _ δ fun t => ?_))
  exact (pathPostcomp_apply hC _ _ _ _ t).trans (Category.comp_id _)

/-- A map which does not move, before a move followed by a map. -/
theorem move_lift_const_comp
    {δ : Path (Hom.base (Y := ⟨X, b⟩) n') (Hom.base (Y := ⟨X, c⟩) n'')}
    (γ : Path (Hom.base (Y := ⟨X, a⟩) n) (Hom.base (Y := ⟨X, c⟩) n''))
    (h : n ≫ lift φ = n') (h' : move n' δ ≫ lift ψ = n'') (ht : ∀ t, γ t = δ t) :
    move n γ ≫ lift (φ ≫ ψ) = n'' := by
  refine (congrArg (_ ≫ ·) (lift_comp_lift φ ψ).symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun x => x ≫ lift ψ) ?_).trans h'))
  exact (move_comp n (lift φ) γ).trans (move_ext h _ _ fun t =>
    (pathPostcomp_apply hC _ _ _ _ t).trans ((Category.comp_id _).trans (ht t)))

/-- A map which does not move, after a move followed by a map. -/
theorem move_lift_comp_const
    {γ : Path (Hom.base (Y := ⟨X, a⟩) n) (Hom.base (Y := ⟨X, b⟩) n')}
    (δ : Path (Hom.base (Y := ⟨X, a⟩) n) (Hom.base (Y := ⟨X, c⟩) n''))
    (h : move n γ ≫ lift φ = n') (h' : n' ≫ lift ψ = n'') (ht : ∀ t, δ t = γ t) :
    move n δ ≫ lift (φ ≫ ψ) = n'' := by
  refine (congrArg (_ ≫ ·) (lift_comp_lift φ ψ).symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun x => x ≫ lift ψ) ?_).trans h'))
  refine (move_comp n (lift φ) δ).trans (((move_comp n (lift φ) γ).trans
    (move_ext rfl _ _ fun t => ?_)).symm.trans h)
  exact (pathPostcomp_apply hC _ _ _ _ t).trans
    ((congrArg (· ≫ _) (ht t).symm).trans (pathPostcomp_apply hC _ _ _ _ t).symm)

/-- An isomorphism backwards goes along the path backwards. -/
theorem move_lift_inv {φ : a ≅ b}
    (γ : Path (Hom.base (Y := ⟨X, a⟩) n) (Hom.base (Y := ⟨X, b⟩) n'))
    (h : move n γ ≫ lift φ.hom = n') : move n' γ.symm ≫ lift φ.inv = n := by
  have e : move n γ = n' ≫ lift φ.inv := by
    refine ((congrArg (fun x => x ≫ lift φ.inv) h.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (move n γ ≫ ·) ?_).trans (Category.comp_id _)))).symm
    rw [lift_comp_lift, φ.hom_inv_id, lift_id]
  refine (move_comp n' (lift φ.inv) γ.symm).trans ((move_ext e.symm _ γ.symm fun t =>
    (pathPostcomp_apply hC _ _ _ _ t).trans (Category.comp_id _)).trans ?_)
  refine (move_trans n γ γ.symm).trans ((move_congr n ?_).trans (move_refl n))
  exact ⟨(Path.Homotopy.reflTransSymm γ).symm⟩

/-- A move followed by a map after a morphism. -/
theorem move_lift_precomp (l : W' ⟶ W) {δ : Path (Hom.base (Y := ⟨X, a⟩) n)
    (Hom.base (Y := ⟨X, b⟩) n')}
    (γ : Path (Hom.base (Y := ⟨X, a⟩) (l ≫ n)) (Hom.base (Y := ⟨X, b⟩) (l ≫ n')))
    (h : move n δ ≫ lift φ = n') (ht : ∀ t, γ t = Hom.base l ≫ δ t) :
    move (l ≫ n) γ ≫ lift φ = l ≫ n' := by
  refine Eq.trans (congrArg (fun x => x ≫ lift φ) ?_)
    ((Category.assoc _ _ _).trans (congrArg (l ≫ ·) h))
  exact ((comp_move l n δ).trans (move_ext rfl _ _ fun t =>
    (pathPrecomp_apply hC _ _ _ _ t).trans (ht t).symm)).symm

/-- A move followed by a map determines the map up to homotopy of the path. -/
theorem eq_of_move_lift [IsIso (Hom.fibre (Y := ⟨X, a⟩) n)]
    {γ δ : Path (Hom.base (Y := ⟨X, a⟩) n) (Hom.base (Y := ⟨X, b⟩) n')} {φ' : a ⟶ b}
    (hh : γ.Homotopic δ) (h : move n γ ≫ lift φ = n') (h' : move n δ ≫ lift φ' = n') :
    φ = φ' :=
  have := isIso_move n γ
  lift_injective_comp (move n γ)
    (h.trans (h'.symm.trans (congrArg (fun x => x ≫ lift φ') (move_congr n hh).symm)))

variable {V Z : F.Elements}

/-- A morphism moved along a path which the composite forgets. -/
theorem move_comp_of_const (m : W ⟶ V) (p : V ⟶ Z) {g : W.base.1 ⟶ V.base.1}
    (Γ : Path (Hom.base m) g) (ht : ∀ t, Γ t ≫ Hom.base p = Hom.base (m ≫ p)) :
    move m Γ ≫ p = m ≫ p :=
  (move_comp m p Γ).trans
    (move_eq_self _ _ fun t => (pathPostcomp_apply hC _ _ _ _ t).trans (ht t))

/-- A morphism moved, composed to one moved along the composed path and mapped. -/
theorem move_comp_lift_of_eq {v : F.obj X} (m : W ⟶ V) (p : V ⟶ ⟨X, a⟩) {ψ : a ⟶ v}
    {k' : W ⟶ ⟨X, v⟩} {g : W.base.1 ⟶ V.base.1} (Γ : Path (Hom.base m) g)
    {δ : Path (Hom.base (Y := ⟨X, a⟩) n) (Hom.base (Y := ⟨X, v⟩) k')} (e : m ≫ p = n)
    (h : move n δ ≫ lift ψ = k') (ht : ∀ t, Γ t ≫ Hom.base p = δ t) :
    move m Γ ≫ p ≫ lift ψ = k' := by
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ h)
  refine (congrArg (· ≫ _) (move_comp m p Γ)).trans ((move_comp _ (lift ψ) _).trans
    (((move_comp n (lift ψ) δ).trans (move_ext (congrArg (fun x => x ≫ lift ψ) e).symm _ _
      fun t => ?_)).symm))
  refine (pathPostcomp_apply hC _ _ _ _ t).trans ((congrArg (· ≫ _) ?_).trans
    (pathPostcomp_apply hC _ _ _ _ t).symm)
  exact ((pathPostcomp_apply hC _ _ _ _ t).trans (ht t)).symm

end Elements

open Elements

variable {X Y Z V : {D : C // P D}} (π : F.Pairing X Y Z) {x x' : F.obj X} {y y' : F.obj Y}
  {W : F.Elements} {n : W ⟶ π.pt x y} {n' : W ⟶ π.pt x' y'}

/-- A pair moved and mapped componentwise, then carried. -/
theorem Pairing.move_toAlong (hn : IsIso (Hom.fibre n)) (hn' : IsIso (Hom.fibre n'))
    (Γ : Path (Hom.base n) (Hom.base (Y := π.pt x' y') n')) (k : Z.1 ⟶ V.1)
    (δ : Path (Hom.base (n ≫ π.toAlong x y k))
      (Hom.base (Y := ⟨V, ((π.along k).obj x').obj y'⟩) (n' ≫ π.toAlong x' y' k)))
    (ht : ∀ t, δ t = Γ t ≫ k) {f : x ⟶ x'} {g : y ⟶ y'}
    (h₁ : move n Γ ≫ π.proj₁ x y ≫ lift f = n' ≫ π.proj₁ x' y')
    (h₂ : move n Γ ≫ π.proj₂ x y ≫ lift g = n' ≫ π.proj₂ x' y') :
    move (n ≫ π.toAlong x y k) δ ≫
        lift (((π.along k).map f).app y ≫ ((π.along k).obj x').map g) =
      n' ≫ π.toAlong x' y' k := by
  have := (@isIso_fibre_comp' _ _ _ _ _ _ _ _ _ _ _ hn (π.isIso_toAlong k) :
      IsIso (Hom.fibre (n ≫ π.toAlong x y k)))
  have := (@isIso_fibre_comp' _ _ _ _ _ _ _ _ _ _ _ hn' (π.isIso_toAlong k) :
      IsIso (Hom.fibre (n' ≫ π.toAlong x' y' k)))
  rw [← π.pathCompare_toAlong Γ k δ ht h₁ h₂]
  exact move_comp_lift_pathCompare δ

end FactorizationHomology.Bridge.DiskFunctor

end

/-
Isomorphisms of values given by paths between morphisms out of one element.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachPairing

/-!
# Comparisons along paths

Two morphisms out of one element to elements over one object, with invertible fibres, and a path
between their bases give an isomorphism of the two objects. It is natural, turns composition of
paths into composition and depends on the homotopy class of the path alone.

* `DiskFunctor.Elements.pathCompare`: the isomorphism; `move_comp_lift_pathCompare`,
  `pathCompare_eq`.
* `pathCompare_trans`, `pathCompare_congr`, `pathCompare_refl`, `pathCompare_natural`,
  `pathCompare_precomp`.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.Elements

universe v u vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P}
  {W W' : F.Elements} {X Y : {D : C // P D}} {a b c a' b' : F.obj X}

/-- The isomorphism of two objects given by a path between morphisms to them from one element. -/
def pathCompare (n : W ⟶ ⟨X, a⟩) (n' : W ⟶ ⟨X, b⟩) [IsIso (Hom.fibre (Y := ⟨X, a⟩) n)]
    [IsIso (Hom.fibre (Y := ⟨X, b⟩) n')]
    (γ : Path (Hom.base (Y := ⟨X, a⟩) n) (Hom.base (Y := ⟨X, b⟩) n')) : a ≅ b :=
  (asIso (Hom.fibre (Y := ⟨X, a⟩) n)).symm ≪≫
    ((F.map W.base X).mapIso (asIso (X := FundamentalGroupoid.mk _) (Y := ⟨_⟩)
      (Path.Homotopic.Quotient.mk γ))).app W.fibre ≪≫ asIso (Hom.fibre (Y := ⟨X, b⟩) n')

variable {n : W ⟶ ⟨X, a⟩} {n' : W ⟶ ⟨X, b⟩} [IsIso (Hom.fibre (Y := ⟨X, a⟩) n)]
  [IsIso (Hom.fibre (Y := ⟨X, b⟩) n')]

/-- The morphism moved along the path, followed by the comparison, is the second morphism. -/
theorem move_comp_lift_pathCompare
    (γ : Path (Hom.base (Y := ⟨X, a⟩) n) (Hom.base (Y := ⟨X, b⟩) n')) :
    move n γ ≫ lift (pathCompare n n' γ).hom = n' := by
  refine (comp_lift _ _).trans (congrArg (Hom.mk (Hom.base (Y := ⟨X, b⟩) n')) ?_)
  simp only [pathCompare, move, Iso.trans_hom, Iso.symm_hom, asIso_inv, Iso.app_hom,
    Functor.mapIso_hom, asIso_hom, Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp,
    show CategoryStruct.comp (obj := FundamentalGroupoid (W.base.1 ⟶ X.1)) (X := ⟨_⟩) (Y := ⟨_⟩)
      (Z := ⟨_⟩) (Path.Homotopic.Quotient.mk γ.symm) (Path.Homotopic.Quotient.mk γ) = 𝟙 _ from
        (Path.Homotopic.Quotient.mk_trans _ _).symm.trans
          (Path.Homotopic.Quotient.eq.2 ⟨(Path.Homotopy.reflSymmTrans γ).symm⟩),
    CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- The comparison is the only such map. -/
theorem pathCompare_eq (γ : Path (Hom.base (Y := ⟨X, a⟩) n) (Hom.base (Y := ⟨X, b⟩) n')) {φ : a ⟶ b}
    (h : move n γ ≫ lift φ = n') : (pathCompare n n' γ).hom = φ :=
  have := isIso_move n γ
  lift_injective_comp (move n γ) ((move_comp_lift_pathCompare γ).trans h.symm)

/-- Homotopic paths compare equally. -/
theorem pathCompare_homotopic {γ δ : Path (Hom.base (Y := ⟨X, a⟩) n) (Hom.base (Y := ⟨X, b⟩) n')}
    (h : γ.Homotopic δ) : pathCompare n n' γ = pathCompare n n' δ := by
  unfold pathCompare
  simp only [Path.Homotopic.Quotient.eq.2 h]

/-- Equal morphisms compare equally along paths with the same stages. -/
theorem pathCompare_congr {m : W ⟶ ⟨X, a⟩} {m' : W ⟶ ⟨X, b⟩} [IsIso (Hom.fibre (Y := ⟨X, a⟩) m)]
    [IsIso (Hom.fibre (Y := ⟨X, b⟩) m')] (h : n = m) (h' : n' = m')
    {γ : Path (Hom.base (Y := ⟨X, a⟩) n) (Hom.base (Y := ⟨X, b⟩) n')}
    {δ : Path (Hom.base (Y := ⟨X, a⟩) m) (Hom.base (Y := ⟨X, b⟩) m')} (ht : ∀ t, γ t = δ t) :
    pathCompare n n' γ = pathCompare m m' δ := by
  subst h h'
  rw [Path.ext (funext ht)]

/-- A comparison along a path that does not move is the map between the morphisms. -/
theorem pathCompare_const (γ : Path (Hom.base (Y := ⟨X, a⟩) n) (Hom.base (Y := ⟨X, b⟩) n'))
    (ht : ∀ t, γ t = Hom.base (Y := ⟨X, a⟩) n) {φ : a ⟶ b} (h : n ≫ lift φ = n') :
    (pathCompare n n' γ).hom = φ :=
  pathCompare_eq γ (by rw [move_eq_self n γ ht, h])

theorem pathCompare_refl : pathCompare n n (Path.refl _) = Iso.refl a :=
  Iso.ext (pathCompare_const _ (fun _ => rfl)
    (by rw [Iso.refl_hom, lift_id]; exact Category.comp_id _))

/-- Comparisons compose as the paths do. -/
theorem pathCompare_trans {n'' : W ⟶ ⟨X, c⟩} [IsIso (Hom.fibre (Y := ⟨X, c⟩) n'')]
    (γ : Path (Hom.base (Y := ⟨X, a⟩) n) (Hom.base (Y := ⟨X, b⟩) n'))
    (δ : Path (Hom.base (Y := ⟨X, b⟩) n') (Hom.base (Y := ⟨X, c⟩) n'')) :
    (pathCompare n n' γ).hom ≫ (pathCompare n' n'' δ).hom =
      (pathCompare n n'' (γ.trans δ)).hom := by
  refine (pathCompare_eq _ ?_).symm
  refine (congrArg (_ ≫ ·) (lift_comp_lift _ _).symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun x => x ≫ lift _) ?_).trans (move_comp_lift_pathCompare δ)))
  refine (congrArg (· ≫ _) (move_trans n γ δ).symm).trans ((move_comp (move n γ) (lift _) δ).trans
    (move_ext (move_comp_lift_pathCompare γ) _ δ fun t => ?_))
  exact (pathPostcomp_apply hC _ _ _ _ t).trans (Category.comp_id _)

/-- The inverse comparison is that of the path backwards. -/
theorem pathCompare_inv
    (γ : Path (Hom.base (Y := ⟨X, a⟩) n) (Hom.base (Y := ⟨X, b⟩) n')) :
    (pathCompare n n' γ).inv = (pathCompare n' n γ.symm).hom := by
  refine Iso.inv_ext ((pathCompare_trans γ γ.symm).trans ?_)
  rw [pathCompare_homotopic (δ := Path.refl _) ⟨(Path.Homotopy.reflTransSymm γ).symm⟩,
    pathCompare_refl]
  rfl

/-- Comparisons are natural. -/
theorem pathCompare_natural {a' b' : F.obj X} (l : W ⟶ W') {m : W' ⟶ ⟨X, a'⟩} {m' : W' ⟶ ⟨X, b'⟩}
    [IsIso (Hom.fibre (Y := ⟨X, a'⟩) m)] [IsIso (Hom.fibre (Y := ⟨X, b'⟩) m')]
    (γ : Path (Hom.base (Y := ⟨X, a⟩) n) (Hom.base (Y := ⟨X, b⟩) n'))
    (δ : Path (Hom.base (Y := ⟨X, a'⟩) m) (Hom.base (Y := ⟨X, b'⟩) m')) {f : a ⟶ a'} {g : b ⟶ b'}
    (hf : n ≫ lift f = l ≫ m) (hg : n' ≫ lift g = l ≫ m')
    (ht : ∀ t, γ t = Hom.base l ≫ δ t) :
    (pathCompare n n' γ).hom ≫ g = f ≫ (pathCompare m m' δ).hom := by
  have := isIso_move n γ
  refine lift_injective_comp (move n γ) ?_
  rw [← lift_comp_lift, ← lift_comp_lift, ← Category.assoc, ← Category.assoc,
    move_comp_lift_pathCompare, hg]
  refine (congrArg (l ≫ ·) (move_comp_lift_pathCompare δ).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ lift _) ?_))
  refine (comp_move l m δ).trans ((move_ext hf.symm _ _ fun t => ?_).trans
    (move_comp n (lift f) γ).symm)
  exact (pathPrecomp_apply hC _ _ _ _ t).trans
    ((ht t).symm.trans ((pathPostcomp_apply hC _ _ _ _ t).trans (Category.comp_id _)).symm)

/-- A morphism moved along a path, composed, is a composite with the moved morphism. -/
theorem move_comp_of_eq {U U' V : F.Elements} {q : U ⟶ U'} (p : U' ⟶ V) (l : U ⟶ W)
    {m : W ⟶ V} (w : q ≫ p = l ≫ m) {g : U.base.1 ⟶ U'.base.1} (Γ : Path (Hom.base q) g)
    {g' : W.base.1 ⟶ V.base.1} (δ : Path (Hom.base m) g')
    (ht : ∀ t, Γ t ≫ Hom.base p = Hom.base l ≫ δ t) : move q Γ ≫ p = l ≫ move m δ :=
  (move_comp q p Γ).trans ((move_ext w _ _ fun t => (pathPostcomp_apply hC _ _ _ _ t).trans
    ((ht t).trans (pathPrecomp_apply hC _ _ _ _ t).symm)).trans (comp_move l m δ).symm)

/-- Two ways round a square of morphisms, moved along paths with the same images. -/
theorem move_comp_eq_move_comp {U V V' Z : F.Elements} {q : U ⟶ V} {r : U ⟶ V'} (p : V ⟶ Z)
    (s : V' ⟶ Z) (w : q ≫ p = r ≫ s) {g : U.base.1 ⟶ V.base.1} (Γ : Path (Hom.base q) g)
    {g' : U.base.1 ⟶ V'.base.1} (δ : Path (Hom.base r) g')
    (ht : ∀ t, Γ t ≫ Hom.base p = δ t ≫ Hom.base s) : move q Γ ≫ p = move r δ ≫ s :=
  (move_comp q p Γ).trans ((move_ext w _ _ fun t => (pathPostcomp_apply hC _ _ _ _ t).trans
    ((ht t).trans (pathPostcomp_apply hC _ _ _ _ t).symm)).trans (move_comp r s δ).symm)

/-- A comparison after a morphism is the comparison. -/
theorem pathCompare_precomp (l : W ⟶ W') {m : W' ⟶ ⟨X, a⟩} {m' : W' ⟶ ⟨X, b⟩}
    [IsIso (Hom.fibre (Y := ⟨X, a⟩) m)] [IsIso (Hom.fibre (Y := ⟨X, b⟩) m')]
    (γ : Path (Hom.base (Y := ⟨X, a⟩) n) (Hom.base (Y := ⟨X, b⟩) n'))
    (δ : Path (Hom.base (Y := ⟨X, a⟩) m) (Hom.base (Y := ⟨X, b⟩) m')) (hn : n = l ≫ m)
    (hn' : n' = l ≫ m') (ht : ∀ t, γ t = Hom.base l ≫ δ t) :
    pathCompare n n' γ = pathCompare m m' δ :=
  Iso.ext <| (Category.comp_id _).symm.trans <| (pathCompare_natural l γ δ (f := 𝟙 a) (g := 𝟙 b)
    (by rw [lift_id, hn]; exact Category.comp_id _)
    (by rw [lift_id, hn']; exact Category.comp_id _) ht).trans (Category.id_comp _)

end FactorizationHomology.Bridge.DiskFunctor.Elements

end

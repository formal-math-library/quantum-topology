import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.ReversedHomotopy

/-!
# The homotopy from the reversed curve to the reversal is natural

A map of finite pointed sets with a map of indices which vanish in the reversed direction carries
the homotopy between the map of the reversed curve and the reversal to the same homotopy. This
rests on a criterion for two homotopies of systems of lines to commute with such maps.

## Main results

* `Canon.Planar.homotopyFamily_transport_comm`
* `Canon.Planar.reversedHomotopy_natural`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon.Planar

variable {S : SymmetricMonoidalQuasicategory.{u}} {m : ℕ}

section System

variable {p p' p₁ p₁' : SegalGamma} {φ : p ⟶ p'} {ψ : p₁ ⟶ p₁'}
  {v v' w w' : MultiSimplex (m + 1)} {q : SimplexCategory}
  {Φ₀ Φ₁ : (Over ((MultiSimplex.firstIndices m).obj w))ᵒᵖ ⥤
    (Over ((MultiSimplex.firstIndices m).obj v))ᵒᵖ}
  {θ₀ : Φ₀ ⋙ (Over.forget _).op ⋙ levelIndex p m ⟶ (Over.forget _).op ⋙ levelIndex p₁ m}
  {θ₁ : Φ₁ ⋙ (Over.forget _).op ⋙ levelIndex p m ⟶ (Over.forget _).op ⋙ levelIndex p₁ m}
  {rl : w (Fin.last m) ⟶ v (Fin.last m)} {α : Φ₀ ⟶ Φ₁}
  {hh : Functor.whiskerRight α ((Over.forget _).op ⋙ levelIndex p m) ≫ θ₁ = θ₀}
  {Φ₀' Φ₁' : (Over ((MultiSimplex.firstIndices m).obj w'))ᵒᵖ ⥤
    (Over ((MultiSimplex.firstIndices m).obj v'))ᵒᵖ}
  {θ₀' : Φ₀' ⋙ (Over.forget _).op ⋙ levelIndex p' m ⟶ (Over.forget _).op ⋙ levelIndex p₁' m}
  {θ₁' : Φ₁' ⋙ (Over.forget _).op ⋙ levelIndex p' m ⟶ (Over.forget _).op ⋙ levelIndex p₁' m}
  {rl' : w' (Fin.last m) ⟶ v' (Fin.last m)} {α' : Φ₀' ⟶ Φ₁'}
  {hh' : Functor.whiskerRight α' ((Over.forget _).op ⋙ levelIndex p' m) ≫ θ₁' = θ₀'}

/-- The homotopies of two systems of lines commute with restrictions and pushes which carry one
system to the other. -/
theorem homotopyFamily_transport_comm (h : w' ⟶ w) (g : v' ⟶ v)
    (e₀ : Φ₀' ⋙ (Over.map ((MultiSimplex.firstIndices m).map g)).op =
      (Over.map ((MultiSimplex.firstIndices m).map h)).op ⋙ Φ₀)
    (e₁ : Φ₁' ⋙ (Over.map ((MultiSimplex.firstIndices m).map g)).op =
      (Over.map ((MultiSimplex.firstIndices m).map h)).op ⋙ Φ₁)
    (hl : rl' ≫ g (Fin.last m) = h (Fin.last m) ≫ rl)
    (hα : ∀ z, (Over.map ((MultiSimplex.firstIndices m).map g)).op.map (α'.app z) =
      eqToHom (Functor.congr_obj e₀ z) ≫
        α.app ((Over.map ((MultiSimplex.firstIndices m).map h)).op.obj z) ≫
          eqToHom (Functor.congr_obj e₁ z).symm)
    (hθ₀ : ∀ z, eqToHom (congrArg (fun F : _ ⥤ (Over ((MultiSimplex.firstIndices m).obj v))ᵒᵖ ↦
        (levelIndex p m).obj (op (F.obj z).unop.left)) e₀.symm) ≫ levelPush φ _ ≫ θ₀'.app z =
      θ₀.app ((Over.map ((MultiSimplex.firstIndices m).map h)).op.obj z) ≫ levelPush ψ _)
    (hθ₁ : ∀ z, eqToHom (congrArg (fun F : _ ⥤ (Over ((MultiSimplex.firstIndices m).obj v))ᵒᵖ ↦
        (levelIndex p m).obj (op (F.obj z).unop.left)) e₁.symm) ≫ levelPush φ _ ≫ θ₁'.app z =
      θ₁.app ((Over.map ((MultiSimplex.firstIndices m).map h)).op.obj z) ≫ levelPush ψ _)
    (c : q ⟶ ⦋1⦌) (s : NerveSection (moritaProjection v q) ((S.gridDiagram m).obj p)) :
    homotopyFamily θ₀' θ₁' rl' α' hh' c (s.transport ((S.gridDiagram m).map φ) g (𝟙 q)) =
      (homotopyFamily θ₀ θ₁ rl α hh c s).transport ((S.gridDiagram m).map ψ) h (𝟙 q) := by
  let hk := (MultiSimplex.firstIndices m).map h
  let gk := (MultiSimplex.firstIndices m).map g
  refine NerveSection.ext (funext fun d ↦ funext fun ⟨σ, x, x₀⟩ ↦ ?_)
  symm
  let τ : ComposableArrows ((Over ((MultiSimplex.firstIndices m).obj w'))ᵒᵖ × Fin 2) d.unop.len :=
    (σ : ComposableArrows _ d.unop.len).prod'
      (SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.map c).app d x₀)).monotone.functor
  let β := Functor.whiskerLeft (Over.map hk).op α
  have E : (Over.map hk).op.prod (𝟭 (Fin 2)) ⋙ joinFunctor α =
      joinFunctor α' ⋙ (Over.map gk).op :=
    (joinFunctor_eq_comp (Over.map hk).op (𝟭 _) α β rfl rfl fun z ↦ by simp [β]).symm.trans
      (joinFunctor_eq_comp (𝟭 _) (Over.map gk).op α' β e₀.symm e₁.symm fun z ↦ hα z)
  have hω : eqToHom (congrArg (fun F : _ ⥤ (Over ((MultiSimplex.firstIndices m).obj v))ᵒᵖ ↦
        (levelIndex p m).obj (op (F.obj τ.right).unop.left)) E) ≫
        levelPush φ _ ≫ (joinFold α' θ₀' θ₁' hh').app τ.right =
      (joinFold α θ₀ θ₁ hh).app (((Over.map hk).op.prod (𝟭 _)).obj τ.right) ≫
        levelPush ψ _ := by
    generalize τ.right = z
    obtain ⟨z, r⟩ := z
    match r with
    | 0 => exact hθ₀ z
    | 1 => exact hθ₁ z
  let x' : (SSet.stdSimplex.obj (v (Fin.last m)) ⊗ SSet.stdSimplex.obj q : SSet.{0}).obj d :=
    ((SSet.stdSimplex.map (h (Fin.last m) ≫ rl)).app d x, x₀)
  refine Eq.trans (congrArg ((S.diagram.map _).app d) (congrArg ((S.diagram.map _).app d)
    (eq_of_heq (NerveSection.app_heq s (y := ((nerveMap ((Over.map hk).op.prod (𝟭 (Fin 2)) ⋙
      joinFunctor α)).app d τ, x')) (Prod.ext rfl (Prod.ext ?_ ?_)))))) ?_
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.stdSimplex.map_comp
      (h (Fin.last m)) rl) d) x).symm
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.stdSimplex.map_id q) d) x₀
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_comp _ _) d)
    _).symm.trans ?_
  refine (congrArg (fun f ↦ (S.diagram.map f).app d _) hω.symm).trans ?_
  refine (map_app_functor_congr E.symm s τ x'
    (levelPush φ _ ≫ (joinFold α' θ₀' θ₁' hh').app τ.right)).symm.trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_comp _ _) d) _).trans ?_
  refine congrArg ((S.diagram.map _).app d) (congrArg ((S.diagram.map _).app d)
    (eq_of_heq (NerveSection.app_heq s (Prod.ext rfl (Prod.ext ?_ ?_)))))
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg SSet.stdSimplex.map hl.symm) d) x).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.stdSimplex.map_comp
      rl' (g (Fin.last m))) d) x
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.stdSimplex.map_id q) d) x₀).symm

end System

/-- Folds keeping the first coordinate and renumbering alike commute with pushes. -/
theorem fold_levelPush_comm {p p' : SegalGamma} (φ : p ⟶ p') (y : Fin m) {k b b' : MultiSimplex m}
    (e : b = b') (θ : (levelIndex p m).obj (op b) ⟶ (levelIndex p m).obj (op k))
    (θ' : (levelIndex p' m).obj (op b') ⟶ (levelIndex p' m).obj (op k))
    (val : ℕ → Option (Fin (k y).len))
    (hθ : ∀ c (j : MultiSimplex.Cell b) d (t : MultiSimplex.Cell k),
      θ.toFun (finProdFinEquiv (c, finPiFinEquiv j)) = some (finProdFinEquiv (d, finPiFinEquiv t)) ↔
        c = d ∧ val (j y) = some (t y) ∧ ∀ i, i ≠ y → (t i : ℕ) = j i)
    (hθ' : ∀ c (j : MultiSimplex.Cell b') d (t : MultiSimplex.Cell k),
      θ'.toFun (finProdFinEquiv (c, finPiFinEquiv j)) =
          some (finProdFinEquiv (d, finPiFinEquiv t)) ↔
        c = d ∧ val (j y) = some (t y) ∧ ∀ i, i ≠ y → (t i : ℕ) = j i) :
    eqToHom (congrArg (fun l ↦ (levelIndex p m).obj (op l)) e) ≫ levelPush φ b' ≫ θ' =
      θ ≫ levelPush φ k := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  refine SegalGamma.Hom.ext (funext fun x ↦ Option.ext fun w ↦ ?_)
  obtain ⟨⟨c, x⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨j, rfl⟩ := finPiFinEquiv.surjective x
  obtain ⟨⟨d, w⟩, rfl⟩ := finProdFinEquiv.surjective w
  obtain ⟨t, rfl⟩ := finPiFinEquiv.surjective w
  refine Option.bind_eq_some_iff.trans (Iff.trans ?_ Option.bind_eq_some_iff.symm)
  constructor
  · rintro ⟨z, hz, hz'⟩
    obtain ⟨⟨c', u⟩, rfl⟩ := finProdFinEquiv.surjective z
    obtain ⟨j', rfl⟩ := finPiFinEquiv.surjective u
    obtain ⟨hc, rfl⟩ := (levelPush_eq_some_iff φ _ c c' j j').1 hz
    obtain ⟨rfl, hy, hne⟩ := (hθ' c' j' d t).1 hz'
    exact ⟨_, (hθ c j' c t).2 ⟨rfl, hy, hne⟩, (levelPush_eq_some_iff φ _ c c' t t).2 ⟨hc, rfl⟩⟩
  · rintro ⟨z, hz, hz'⟩
    obtain ⟨⟨d₀, u⟩, rfl⟩ := finProdFinEquiv.surjective z
    obtain ⟨t₀, rfl⟩ := finPiFinEquiv.surjective u
    obtain ⟨hd, rfl⟩ := (levelPush_eq_some_iff φ _ d₀ d t₀ t).1 hz'
    obtain ⟨rfl, hy, hne⟩ := (hθ c j d₀ t).1 hz
    exact ⟨_, (levelPush_eq_some_iff φ _ c d j j).2 ⟨hd, rfl⟩, (hθ' d j d t).2 ⟨rfl, hy, hne⟩⟩

section Cells

variable {p : SegalGamma} {k : MultiSimplex m} (y : Fin m) (a : k y ⟶ ⦋0⦌)

/-- The cells of the reversed lines, renumbered. -/
theorem rideFold_reversed_eq_some_iff {k₀ : MultiSimplex m} (r : k ⟶ k₀) (z : Over k)
    (c : Fin p.card)
    (j : MultiSimplex.Cell ((piOver (rideFamily (Curve.reversed (𝟙 p)) r y a)).obj z).left)
    (d : Fin p.card) (t : MultiSimplex.Cell z.left) :
    (rideFoldMap (Curve.reversed (𝟙 p)) r y a z).toFun
        (finProdFinEquiv (c, finPiFinEquiv j)) = some (finProdFinEquiv (d, finPiFinEquiv t)) ↔
      c = d ∧ (if hj : 1 ≤ (j y : ℕ) ∧ (j y : ℕ) ≤ (z.left y).len then
          some (⟨(z.left y).len - j y, by omega⟩ : Fin (z.left y).len) else none) = some (t y) ∧
        ∀ i, i ≠ y → (t i : ℕ) = j i := by
  refine (rideFoldMap_eq_some_iff _ _ y a z c j (d, t)).trans ?_
  unfold Folds
  rw [Curve.reversed_afterValue]
  split_ifs with hj
  · show (some c).map _ = _ ∧ _ ↔ _
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_assoc]
  · simp

/-- The cells of the reversed maps, renumbered. -/
theorem revFold_reversed_eq_some_iff {G : (Over k)ᵒᵖ ⥤ (Over k)ᵒᵖ}
    (hG : G = (MultiSimplex.revOver (reversedPlace y ∘ Fin.castSucc) k).op) (z : Over k)
    (c : Fin p.card) (j : MultiSimplex.Cell (G.obj (op z)).unop.left) (d : Fin p.card)
    (t : MultiSimplex.Cell z.left) :
    (revFold p (reversedPlace y ∘ Fin.castSucc) hG (op z)).toFun
        (finProdFinEquiv (c, finPiFinEquiv j)) = some (finProdFinEquiv (d, finPiFinEquiv t)) ↔
      c = d ∧ (if hj : (j y : ℕ) < (z.left y).len then
          some (⟨j y, hj⟩ : Fin (z.left y).len).rev else none) = some (t y) ∧
        ∀ i, i ≠ y → (t i : ℕ) = j i := by
  refine (revFold_eq_some_iff p y _ (reversedPlace_castSucc_self y)
    (fun _ h ↦ reversedPlace_castSucc_of_ne y h) hG z c j d t).trans ?_
  split_ifs with hj
  · show (some c).map _ = _ ∧ _ ↔ _
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_assoc]
  · simp

end Cells

section Lines

variable {p p' : SegalGamma} {k k' : MultiSimplex m} (φ : p ⟶ p') (h : k' ⟶ k) (y : Fin m)
  (hy : (k y).len = 0) (hy' : (k' y).len = 0) {r : k ⟶ k} (hr : r = 𝟙 k) {r' : k' ⟶ k'}
  (hr' : r' = 𝟙 k') (a : k y ⟶ ⦋0⦌) (a' : k' y ⟶ ⦋0⦌)

/-- The reversed curve with any tag restricts that with the tag of an identity. -/
def Curve.Restricts.reversedTag :
    Curve.Restricts (Curve.reversed φ) (Curve.reversed (𝟙 p)) (𝟙 (⦋0⦌ : SimplexCategory))
      (𝟙 p) φ where
  under t := t
  vertex_eq _ := rfl
  up_eq _ := rfl
  tag_eq _ := ((Category.id_comp _).trans (Category.id_comp _)).symm
  order _ _ h := Or.inl h
  cover s _ _ := ⟨s, rfl, Subsingleton.elim (α := Fin 1) _ _⟩

/-- The reversed curve with any tag restricts that with the tag of the identity of its target. -/
def Curve.Restricts.reversedTag' :
    Curve.Restricts (Curve.reversed φ) (Curve.reversed (𝟙 p')) (𝟙 (⦋0⦌ : SimplexCategory))
      φ (𝟙 p') where
  under t := t
  vertex_eq _ := rfl
  up_eq _ := rfl
  tag_eq _ := ((congrArg (φ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)).symm
  order _ _ h := Or.inl h
  cover s _ _ := ⟨s, rfl, Subsingleton.elim (α := Fin 1) _ _⟩

include φ hy hr hr' in
/-- The reversed lines of identities commute with a map of indices. -/
theorem rideOver_reversed_map :
    rideOver (Curve.reversed (𝟙 p')) r' y a' ⋙ (Over.map h).op =
      (Over.map h).op ⋙ rideOver (Curve.reversed (𝟙 p)) r y a := by
  subst hr hr'
  have e : (fun i ↦ rideFamily (Curve.reversed (𝟙 p')) (𝟙 k') y a' i ⋙ Over.map (h i)) =
      fun i ↦ Over.map (h i) ⋙ rideFamily (Curve.reversed (𝟙 p)) (𝟙 k) y a i := by
    funext i
    rcases eq_or_ne i y with rfl | hi
    · rw [rideFamily_self, rideFamily_self]
      have e₁ := lineFunctor_restricts (Curve.Restricts.reversedTag φ) (a := a) (a' := a')
        (h := h i) (Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _) (𝟙 (k i)) rfl
      have e₂ := lineFunctor_restricts (Curve.Restricts.reversedTag' φ) (a := a') (a' := a')
        (h := 𝟙 (k' i)) (Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _) (h i) (by
          have := ((h i).toOrderHom 0).isLt
          exact Fin.ext (show ((h i).toOrderHom 0 : ℕ) = 0 by omega))
      rw [Over.mapId_eq, Functor.comp_id] at e₁
      rw [Over.mapId_eq, Functor.id_comp] at e₂
      exact e₂.symm.trans e₁
    · rw [rideFamily_of_ne _ _ y a' hi, rideFamily_of_ne _ _ y a hi]
      show Over.map (𝟙 _) ⋙ Over.map (h i) = Over.map (h i) ⋙ Over.map (𝟙 _)
      rw [Over.mapId_eq, Over.mapId_eq, Functor.id_comp, Functor.comp_id]
  exact congrArg (fun Φ ↦ (piOver Φ).op) e

include hy hr hr' in
/-- The reversed maps commute with a map of indices which vanish in the reversed direction. -/
theorem piOver_rev_map :
    (piOver (otherFamily r' y (Over.post (X := k' y) SimplexCategory.rev))).op ⋙ (Over.map h).op =
      (Over.map h).op ⋙
        (piOver (otherFamily r y (Over.post (X := k y) SimplexCategory.rev))).op := by
  have e : MultiSimplex.revHom (reversedPlace y ∘ Fin.castSucc) h = h :=
    MultiSimplex.hom_ext_values fun i x ↦ by
      rcases eq_or_ne i y with rfl | hi
      · have := ((MultiSimplex.revHom (reversedPlace i ∘ Fin.castSucc) h i).toOrderHom x).isLt
        have := ((h i).toOrderHom x).isLt
        omega
      · rw [MultiSimplex.revHom_neg _ _ (reversedPlace_castSucc_of_ne y hi)]
  rw [piOver_otherFamily_rev y r' hr', piOver_otherFamily_rev y r hr]
  have e' := MultiSimplex.map_comp_revOver (reversedPlace y ∘ Fin.castSucc) h
  rw [e] at e'
  exact congrArg Functor.op e'.symm

/-- The inclusions into the reversed lines commute with a map of indices. -/
theorem reversedTransform_map (z : (Over k')ᵒᵖ) :
    (Over.map h).op.map ((NatTrans.op (piOverMap (rideNat (Curve.reversed (𝟙 p')) r' y a'
        (Curve.reversedNat (𝟙 p') hy' a')))).app z) =
      eqToHom (Functor.congr_obj (rideOver_reversed_map φ h y hy hr hr' a a') z) ≫
        (NatTrans.op (piOverMap (rideNat (Curve.reversed (𝟙 p)) r y a
          (Curve.reversedNat (𝟙 p) hy a)))).app ((Over.map h).op.obj z) ≫
          eqToHom (Functor.congr_obj (piOver_rev_map h y hy hr hr') z).symm := by
  refine Quiver.Hom.unop_inj (Over.OverMorphism.ext (funext fun i ↦ SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun u ↦ Fin.ext ?_))))
  have hlen := congrArg (fun F : _ ⥤ (Over k)ᵒᵖ ↦ ((F.obj z).unop.left i).len)
    (piOver_rev_map h y hy hr hr')
  refine Eq.trans ?_ (unop_left_val_conj
    (Functor.congr_obj (rideOver_reversed_map φ h y hy hr hr' a a') z)
    ((NatTrans.op (piOverMap (rideNat (Curve.reversed (𝟙 p)) r y a
      (Curve.reversedNat (𝟙 p) hy a)))).app ((Over.map h).op.obj z))
    (Functor.congr_obj (piOver_rev_map h y hy hr hr') z).symm i u
    ⟨u, lt_of_lt_of_eq u.isLt (congrArg (· + 1) hlen)⟩ rfl).symm
  rcases eq_or_ne i y with rfl | hi
  · let zi : Over (k' i) := Over.mk (z.unop.hom i)
    let u' : Fin (((Over.post (X := k' i) SimplexCategory.rev).obj zi).left.len + 1) :=
      ⟨u, lt_of_lt_of_eq u.isLt (congrArg (· + 1) (len_other_self r' i zi))⟩
    refine (rideNat_val_self (Curve.reversed (𝟙 p')) r' i a' (Curve.reversedNat (𝟙 p') hy' a') zi u
      u' rfl).trans ?_
    exact (rideNat_val_self (Curve.reversed (𝟙 p)) r i a (Curve.reversedNat (𝟙 p) hy a)
      ((Over.map (h i)).obj zi) _ u' rfl).symm
  · let zi : Over (k' i) := Over.mk (z.unop.hom i)
    refine (rideNat_val_of_ne (Curve.reversed (𝟙 p')) r' y a' (Curve.reversedNat (𝟙 p') hy' a') hi
      zi u).trans ?_
    exact (rideNat_val_of_ne (Curve.reversed (𝟙 p)) r y a (Curve.reversedNat (𝟙 p) hy a) hi
      ((Over.map (h i)).obj zi) ⟨u, _⟩).symm

/-- The fold of the reversed curve commutes with pushes and restrictions. -/
theorem rideFold_reversed_map {k₀ k₀' : MultiSimplex m} (r : k ⟶ k₀) (r' : k' ⟶ k₀')
    (z : Over k')
    (e : ((piOver (rideFamily (Curve.reversed (𝟙 p)) r y a)).obj ((Over.map h).obj z)).left =
      ((piOver (rideFamily (Curve.reversed (𝟙 p')) r' y a')).obj z).left) :
    eqToHom (congrArg (fun l ↦ (levelIndex p m).obj (op l)) e) ≫
        levelPush φ ((piOver (rideFamily (Curve.reversed (𝟙 p')) r' y a')).obj z).left ≫
        rideFoldMap (Curve.reversed (𝟙 p')) r' y a' z =
      rideFoldMap (Curve.reversed (𝟙 p)) r y a ((Over.map h).obj z) ≫ levelPush φ z.left :=
  fold_levelPush_comm φ y e _ _
    (fun J ↦ if h : 1 ≤ J ∧ J ≤ (z.left y).len then
      some (⟨(z.left y).len - J, by omega⟩ : Fin (z.left y).len) else none)
    (rideFold_reversed_eq_some_iff (p := p) y a r ((Over.map h).obj z))
    (rideFold_reversed_eq_some_iff (p := p') y a' r' z)

end Lines

variable {p p' : SegalGamma} {v v' : MultiSimplex (m + 1)} (φ : p ⟶ p') (g : v' ⟶ v) (y : Fin m)
  (hy : (v y.castSucc).len = 0) (hy' : (v' y.castSucc).len = 0)
  (a : v y.castSucc ⟶ ⦋0⦌) (a' : v' y.castSucc ⟶ ⦋0⦌)
  (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn m))
  (hv : ∀ i : Fin m, (v i.castSucc).len ≤ 1) (hv' : ∀ i : Fin m, (v' i.castSucc).len ≤ 1)

/-- The renumbering of the reversed maps commutes with pushes and restrictions. -/
theorem reversedFold_map (z : (Over ((MultiSimplex.firstIndices m).obj v'))ᵒᵖ)
    (e : ((piOver (otherFamily ((MultiSimplex.firstIndices m).map (𝟙 v)) y
        (Over.post (X := (MultiSimplex.firstIndices m).obj v y) SimplexCategory.rev))).obj
          ((Over.map ((MultiSimplex.firstIndices m).map g)).obj z.unop)).left =
      ((piOver (otherFamily ((MultiSimplex.firstIndices m).map (𝟙 v')) y
        (Over.post (X := (MultiSimplex.firstIndices m).obj v' y) SimplexCategory.rev))).obj
          z.unop).left) :
    eqToHom (congrArg (fun l ↦ (levelIndex p m).obj (op l)) e) ≫ levelPush φ _ ≫
        (reversedFold p' (v := v') y).app z =
      (reversedFold p (v := v) y).app
          ((Over.map ((MultiSimplex.firstIndices m).map g)).op.obj z) ≫
        levelPush φ z.unop.left :=
  fold_levelPush_comm φ y e _ _
    (fun J ↦ if h : J < (z.unop.left y).len then
      some (⟨J, h⟩ : Fin (z.unop.left y).len).rev else none)
    (revFold_reversed_eq_some_iff (p := p) y
      (piOver_otherFamily_rev y _ ((MultiSimplex.firstIndices m).map_id v))
      ((Over.map ((MultiSimplex.firstIndices m).map g)).obj z.unop))
    (revFold_reversed_eq_some_iff (p := p') y
      (piOver_otherFamily_rev y _ ((MultiSimplex.firstIndices m).map_id v')) z.unop)

/-- **The homotopy from the reversed curve to the reversal is natural.** -/
theorem reversedHomotopy_natural :
    (S.moritaGamma m).map (Prod.mkHom φ g.op : (p, op v) ⟶ (p', op v')) ▷
        SSet.stdSimplex.obj ⦋1⦌ ≫ (reversedHomotopy p' y hgood hv' hy' a').h =
      (reversedHomotopy p y hgood hv hy a).h ≫
        (S.moritaGamma m).map (Prod.mkHom φ g.op : (p, op v) ⟶ (p', op v')) := by
  let F := MultiSimplex.firstIndices m
  have e₀ := rideOver_reversed_map φ (F.map g) y hy (F.map_id v) (F.map_id v') a a'
  have e₁ := piOver_rev_map (F.map g) y hy (F.map_id v) (F.map_id v')
  ext d ⟨x, t⟩
  exact Subtype.ext (homotopyFamily_transport_comm (φ := φ) (ψ := φ)
    (θ₀ := rideFold (Curve.reversed (𝟙 p)) (F.map (𝟙 v)) y a (Curve.isValid_reversed (𝟙 p)))
    (θ₀' := rideFold (Curve.reversed (𝟙 p')) (F.map (𝟙 v')) y a' (Curve.isValid_reversed (𝟙 p')))
    (θ₁ := reversedFold p (v := v) y) (θ₁' := reversedFold p' (v := v') y)
    (α := reversedTransform p y hy a) (α' := reversedTransform p' y hy' a') g g e₀ e₁
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    (reversedTransform_map φ (F.map g) y hy hy' (F.map_id v) (F.map_id v') a a')
    (fun z ↦ rideFold_reversed_map φ (F.map g) y a a' (F.map (𝟙 v)) (F.map (𝟙 v')) z.unop
      (congrArg (fun F : _ ⥤ (Over _)ᵒᵖ ↦ (F.obj z).unop.left) e₀.symm))
    (fun z ↦ reversedFold_map φ g y z
      (congrArg (fun F : _ ⥤ (Over _)ᵒᵖ ↦ (F.obj z).unop.left) e₁.symm)) _ x.1)

end Canon.Planar

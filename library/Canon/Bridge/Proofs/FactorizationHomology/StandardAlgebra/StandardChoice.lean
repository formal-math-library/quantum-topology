import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.StandardCells

/-!
# The map from the nerve with the structure of comodules at the standard objects

* `FactorizationHomology.Bridge.stdChoice`: the tensor functors of comodules at the standard
  morphisms;
* `stdMap`: the map from the nerve to `PrOp k`;
* `stdMap_assoc`, `stdMap_unitLeft`, `stdMap_unitRight`, `stdMap_braid`: its values present the
  associator, the inverse unitors and the braiding.
-/

universe w

open CategoryTheory Limits MonoidalCategory Simplicial Opposite PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

/-- A second simplex with an identity on the right is sent to a homotopy. -/
theorem PseudoData.toHom_app_mk₂_id {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w} C]
    (P : PseudoData k C) (Q : P.Choice) {a b : C} (f : a ⟶ b) :
    (P.toCellMap Q).toHom.app (op ⦋2⦌) (ComposableArrows.mk₂ f (𝟙 b)) =
      PrOp.homotopy (𝟙 (P.strictChoice Q f).1) := by
  have e : (P.strictChoice Q f).1 = (P.strictChoice Q f).1 ≫ (P.strictChoice Q (𝟙 b)).1 := by
    rw [P.strictChoice_id Q b, Category.comp_id]
  refine ((P.toHom_app_mk₂ Q f (𝟙 b) (Category.comp_id f)).trans (congrArg (PrOp.triangle _ _)
    (P.choiceCell_right _ (P.strictChoice_id Q b) rfl _ e))).trans ?_
  have key : ∀ (q : P.obj b ⟶ P.obj b) (_ : q = 𝟙 _)
      (h : (P.strictChoice Q f).1 = (P.strictChoice Q f).1 ≫ q),
      PrOp.triangle (P.strictChoice Q f).1 q (eqToHom h) =
        PrOp.homotopy (𝟙 (P.strictChoice Q f).1) := by
    intro q hq h
    subst hq
    rfl
  exact key _ (congrArg Sigma.fst (P.strictChoice_id Q b)) e

theorem PseudoData.toHom_app_mk₂_id_of_eq {k : Type w} [CommRing k] {C : Type (w + 2)}
    [Category.{w} C] (P : PseudoData k C) (Q : P.Choice) {a b : C} {f : a ⟶ b}
    {g : P.obj a ⟶ P.obj b} {η : g ⟶ P.map f} (h : P.strictChoice Q f = ⟨g, η⟩) :
    (P.toCellMap Q).toHom.app (op ⦋2⦌) (ComposableArrows.mk₂ f (𝟙 b)) = PrOp.homotopy (𝟙 g) := by
  rw [P.toHom_app_mk₂_id Q f, h]

theorem PseudoData.toHom_app_mk₁_of_eq {k : Type w} [CommRing k] {C : Type (w + 2)}
    [Category.{w} C] (P : PseudoData k C) (Q : P.Choice) {a b : C} {f : a ⟶ b}
    {g : P.obj a ⟶ P.obj b} {η : g ⟶ P.map f} (h : P.strictChoice Q f = ⟨g, η⟩) :
    (P.toCellMap Q).toHom.app (op ⦋1⦌) (ComposableArrows.mk₁ f) = PrOp.edge g := by
  rw [P.toHom_app_mk₁ Q f, h]

variable (k : Type w) [Field k] (H : Type w) [CommRing H] [HopfAlgebra k H]

/-- Three members to the only one. -/
abbrev assocM : stdTag.{w} 3 ⟶ stdTag 1 := stdMor (n := 3) (m := 1) fun _ => some (0 : Fin 1)

/-- The choice of a morphism of families compatible with the one at `f`. -/
abbrev stdMate {a b : Tagged.{w}} {f : a ⟶ b} {g : stdValue k H a ⟶ stdValue k H b}
    (ξ : stdTo k H a ≫ repHom k H f.hom ⟶ g ≫ stdTo k H b) :
    Σ g : stdValue k H a ⟶ stdValue k H b, (g ⟶ (stdPseudo k H).map f) :=
  ⟨g, (repTagged k H).mate (stdValue k H) (stdTo k H) (stdBack k H) (stdDelta k H) ξ⟩

open scoped Classical in
/-- A prescribed value at one morphism. -/
def valueOn {a b : Tagged.{w}} (M : a ⟶ b)
    (s : Σ g : stdValue k H a ⟶ stdValue k H b, (g ⟶ (stdPseudo k H).map M))
    (d : ∀ f : a ⟶ b, Σ g : stdValue k H a ⟶ stdValue k H b, (g ⟶ (stdPseudo k H).map f))
    (f : a ⟶ b) : Σ g : stdValue k H a ⟶ stdValue k H b, (g ⟶ (stdPseudo k H).map f) :=
  if h : M = f then h ▸ s else d f

theorem valueOn_self {a b : Tagged.{w}} (M : a ⟶ b)
    (s : Σ g : stdValue k H a ⟶ stdValue k H b, (g ⟶ (stdPseudo k H).map M))
    (d : ∀ f : a ⟶ b, Σ g : stdValue k H a ⟶ stdValue k H b, (g ⟶ (stdPseudo k H).map f)) :
    valueOn k H M s d M = s :=
  dif_pos rfl

theorem valueOn_of_ne {a b : Tagged.{w}} {M f : a ⟶ b} (h : M ≠ f)
    (s : Σ g : stdValue k H a ⟶ stdValue k H b, (g ⟶ (stdPseudo k H).map M))
    (d : ∀ f : a ⟶ b, Σ g : stdValue k H a ⟶ stdValue k H b, (g ⟶ (stdPseudo k H).map f)) :
    valueOn k H M s d f = d f :=
  dif_neg h

/-- The tensor functors of comodules at the standard morphisms. -/
def stdChoice : (stdPseudo k H).Choice := fun {a b} =>
  match a, b with
  | Sum.inr 0, Sum.inr 1 => valueOn k H unitM (stdMate k H (unitXi k H))
      fun f => ⟨(stdPseudo k H).map f, 𝟙 _⟩
  | Sum.inr 2, Sum.inr 1 => valueOn k H mulM (stdMate k H (mulXi k H))
      fun f => ⟨(stdPseudo k H).map f, 𝟙 _⟩
  | Sum.inr 3, Sum.inr 1 => valueOn k H assocM
      (stdMate k H (compXi k H mulLeft_mul (mulLeftXi k H) (mulXi k H)))
      fun f => ⟨(stdPseudo k H).map f, 𝟙 _⟩
  | Sum.inr 3, Sum.inr 2 => valueOn k H mulLeftM (stdMate k H (mulLeftXi k H))
      (valueOn k H mulRightM (stdMate k H (mulRightXi k H))
        fun f => ⟨(stdPseudo k H).map f, 𝟙 _⟩)
  | Sum.inr 1, Sum.inr 2 => valueOn k H unitLeftM (stdMate k H (unitLeftXi k H))
      (valueOn k H unitRightM (stdMate k H (unitRightXi k H))
        fun f => ⟨(stdPseudo k H).map f, 𝟙 _⟩)
  | Sum.inr 2, Sum.inr 2 => valueOn k H swapM (stdMate k H (swapXi k H))
      fun f => ⟨(stdPseudo k H).map f, 𝟙 _⟩
  | _, _ => fun f => ⟨(stdPseudo k H).map f, 𝟙 _⟩

/-- The strict choice. -/
abbrev stdStrict : (stdPseudo k H).Choice :=
  (stdPseudo k H).strictChoice (stdChoice k H)

theorem not_eqToHom_of_ne {n m : Fin 4} (hnm : n ≠ m) (f : stdTag.{w} n ⟶ stdTag m) :
    ¬ ∃ e : stdTag.{w} n = stdTag m, f = eqToHom e :=
  fun ⟨e, _⟩ => hnm (Sum.inr.inj e)

theorem stdStrict_of_ne {n m : Fin 4} (hnm : n ≠ m) (f : stdTag.{w} n ⟶ stdTag m)
    {s : Σ g : stdValue k H (stdTag n) ⟶ stdValue k H (stdTag m), (g ⟶ (stdPseudo k H).map f)}
    (e : stdChoice k H f = s) : stdStrict k H f = s :=
  ((stdPseudo k H).strictChoice_of_not _ f (not_eqToHom_of_ne hnm f)).trans e

theorem stdStrict_mulM : stdStrict k H mulM = stdMate k H (mulXi k H) :=
  stdStrict_of_ne k H (by decide) mulM (by unfold stdChoice; exact valueOn_self k H _ _ _)

theorem stdStrict_assocM : stdStrict k H assocM =
    stdMate k H (compXi k H mulLeft_mul (mulLeftXi k H) (mulXi k H)) :=
  stdStrict_of_ne k H (by decide) assocM (by unfold stdChoice; exact valueOn_self k H _ _ _)

theorem stdStrict_unitM : stdStrict k H unitM = stdMate k H (unitXi k H) :=
  stdStrict_of_ne k H (by decide) unitM (by unfold stdChoice; exact valueOn_self k H _ _ _)

theorem stdStrict_mulLeftM : stdStrict k H mulLeftM = stdMate k H (mulLeftXi k H) :=
  stdStrict_of_ne k H (by decide) mulLeftM (valueOn_self k H _ _ _)

theorem stdStrict_mulRightM : stdStrict k H mulRightM = stdMate k H (mulRightXi k H) := by
  refine stdStrict_of_ne k H (by decide) mulRightM
    ((valueOn_of_ne k H (fun h => ?_) _ _).trans (valueOn_self k H _ _ _))
  exact absurd (congrFun (congrArg (fun f => f.hom.index) h) (1 : Fin 3))
    (by decide : (some (0 : Fin 2)) ≠ some 1)

theorem stdStrict_unitLeftM : stdStrict k H unitLeftM = stdMate k H (unitLeftXi k H) :=
  stdStrict_of_ne k H (by decide) unitLeftM (valueOn_self k H _ _ _)

theorem stdStrict_unitRightM : stdStrict k H unitRightM = stdMate k H (unitRightXi k H) := by
  refine stdStrict_of_ne k H (by decide) unitRightM
    ((valueOn_of_ne k H (fun h => ?_) _ _).trans (valueOn_self k H _ _ _))
  exact absurd (congrFun (congrArg (fun f => f.hom.index) h) (0 : Fin 1))
    (by decide : (some (1 : Fin 2)) ≠ some 0)

theorem stdStrict_swapM : stdStrict k H swapM = stdMate k H (swapXi k H) := by
  have e : stdChoice k H (swapM : stdTag.{w} 2 ⟶ stdTag 2) = stdMate k H (swapXi k H) := by
    unfold stdChoice
    exact valueOn_self k H _ _ _
  refine ((stdPseudo k H).strictChoice_of_not _ _ ?_).trans e
  rintro ⟨e, he⟩
  exact absurd (congrFun (congrArg (fun f => f.hom.index) he) (0 : Fin 2))
    (by decide : (some (1 : Fin 2)) ≠ some 0)

theorem stdStrict_id (a : Tagged.{w}) :
    stdStrict k H (𝟙 a) = stdMate k H (f := 𝟙 a) (g := 𝟙 (stdValue k H a)) (idXi k H a) :=
  ((stdPseudo k H).strictChoice_id _ a).trans (congrArg (Sigma.mk _)
    ((repTagged k H).mate_unit (stdValue k H) (stdTo k H) (stdBack k H) (stdEps k H)
      (stdDelta k H) _ a).symm)

/-- The map from the nerve to `PrOp k`. -/
def stdMap : (nerve Tagged.{w} : SSet.{w + 2}) ⟶ PrOp.{w} k :=
  ((stdPseudo k H).toCellMap (stdChoice k H)).toHom

/-- The value at two composable morphisms with compatible morphisms of families. -/
theorem stdMap_mk₂ {a b c : Tagged.{w}} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (e : f ≫ g = h)
    {f' : stdValue k H a ⟶ stdValue k H b} {g' : stdValue k H b ⟶ stdValue k H c}
    {h' : stdValue k H a ⟶ stdValue k H c}
    {ξf : stdTo k H a ≫ repHom k H f.hom ⟶ f' ≫ stdTo k H b}
    {ξg : stdTo k H b ≫ repHom k H g.hom ⟶ g' ≫ stdTo k H c}
    {ξh : stdTo k H a ≫ repHom k H h.hom ⟶ h' ≫ stdTo k H c}
    (Sf : stdStrict k H f = stdMate k H ξf) (Sg : stdStrict k H g = stdMate k H ξg)
    (Sh : stdStrict k H h = stdMate k H ξh) (α : h' ⟶ f' ≫ g')
    (hα : ∀ x, cellApp ((repTagged k H).cell e) ((Hom.functor (stdTo k H a)).obj x) ≫
        (Hom.functor (repHom k H g.hom)).map (cellApp ξf x) ≫
          cellApp ξg ((Hom.functor f').obj x) =
      cellApp ξh x ≫ (Hom.functor (stdTo k H c)).map (cellApp α x)) :
    (stdMap k H).app (op ⦋2⦌) (ComposableArrows.mk₂ f g) = PrOp.triangle f' g' α :=
  ((stdPseudo k H).toHom_app_mk₂ (stdChoice k H) f g e).trans
    ((repTagged k H).choiceCell_eq_of_mates (stdValue k H) (stdTo k H) (stdBack k H)
      (stdEps k H) (stdDelta k H) _ (stdStrict k H) e Sf Sg Sh α hα)

/-- A pair with an identity on the right goes to a homotopy. -/
theorem stdMap_mk₂_id {a b : Tagged.{w}} {f : a ⟶ b} {g : stdValue k H a ⟶ stdValue k H b}
    {ξ : stdTo k H a ≫ repHom k H f.hom ⟶ g ≫ stdTo k H b}
    (S : stdStrict k H f = stdMate k H ξ) :
    (stdMap k H).app (op ⦋2⦌) (ComposableArrows.mk₂ f (𝟙 b)) = PrOp.homotopy (𝟙 g) :=
  (stdPseudo k H).toHom_app_mk₂_id_of_eq (stdChoice k H) S

/-- The unit edge. -/
theorem stdMap_unit :
    (stdMap k H).app (op ⦋1⦌) (ComposableArrows.mk₁ unitM) = PrOp.edge (unitHom (comodPr k H)) :=
  (stdPseudo k H).toHom_app_mk₁_of_eq (stdChoice k H) (stdStrict_unitM k H)

theorem stdMap_mulLeft :
    (stdMap k H).app (op ⦋2⦌) (ComposableArrows.mk₂ mulLeftM mulM) =
      PrOp.triangle (tensorLeftHom (comodPr k H) (isCocontinuousMultilinear_comodTensor k H))
        (tensorHom (comodPr k H) (isCocontinuousMultilinear_comodTensor k H)) (𝟙 _) :=
  stdMap_mk₂ k H mulLeft_mul (stdStrict_mulLeftM k H) (stdStrict_mulM k H)
    (stdStrict_assocM k H) (𝟙 _) fun x => (cellApp_compXi k H mulLeft_mul _ _ x).symm.trans
      ((Category.comp_id _).symm.trans
        (congrArg (cellApp _ x ≫ ·) ((Hom.functor (stdTo k H (stdTag 1))).map_id _).symm))

/-- The associativity cells present the associator. -/
theorem stdMap_assoc :
    PrOp.IsCompositeCell ((stdMap k H).app (op ⦋2⦌) (ComposableArrows.mk₂ mulRightM mulM))
      ((stdMap k H).app (op ⦋2⦌) (ComposableArrows.mk₂ assocM (𝟙 _)))
      (tensorRightHom (comodPr k H) (isCocontinuousMultilinear_comodTensor k H))
      (tensorHom (comodPr k H) (isCocontinuousMultilinear_comodTensor k H))
      (𝟙 _ ≫ associatorCell (comodPr k H) (isCocontinuousMultilinear_comodTensor k H)) :=
  ⟨_, associatorCell (comodPr k H) (isCocontinuousMultilinear_comodTensor k H), 𝟙 _,
    stdMap_mk₂ k H mulRight_mul (stdStrict_mulRightM k H) (stdStrict_mulM k H)
      (stdStrict_assocM k H) _ (assoc_equation k H),
    stdMap_mk₂_id k H (stdStrict_assocM k H), rfl⟩

/-- The cells of the unit on the left present the inverse of the left unitor. -/
theorem stdMap_unitLeft :
    PrOp.IsCompositeCell ((stdMap k H).app (op ⦋2⦌) (ComposableArrows.mk₂ unitLeftM mulM))
      ((stdMap k H).app (op ⦋2⦌) (ComposableArrows.mk₂ (𝟙 (stdTag.{w} 1)) (𝟙 _)))
      (unitLeftHom (comodPr k H))
      (tensorHom (comodPr k H) (isCocontinuousMultilinear_comodTensor k H))
      (Groupoid.inv (leftUnitorCell (comodPr k H) (isCocontinuousMultilinear_comodTensor k H))) :=
  ⟨_, _, 𝟙 _,
    stdMap_mk₂ k H unitLeft_mul (stdStrict_unitLeftM k H) (stdStrict_mulM k H)
      (stdStrict_id k H _) _ (unitLeft_equation k H),
    stdMap_mk₂_id k H (stdStrict_id k H _), Category.id_comp _⟩

/-- The cells of the unit on the right present the inverse of the right unitor. -/
theorem stdMap_unitRight :
    PrOp.IsCompositeCell ((stdMap k H).app (op ⦋2⦌) (ComposableArrows.mk₂ unitRightM mulM))
      ((stdMap k H).app (op ⦋2⦌) (ComposableArrows.mk₂ (𝟙 (stdTag.{w} 1)) (𝟙 _)))
      (unitRightHom (comodPr k H))
      (tensorHom (comodPr k H) (isCocontinuousMultilinear_comodTensor k H))
      (Groupoid.inv (rightUnitorCell (comodPr k H) (isCocontinuousMultilinear_comodTensor k H))) :=
  ⟨_, _, 𝟙 _,
    stdMap_mk₂ k H unitRight_mul (stdStrict_unitRightM k H) (stdStrict_mulM k H)
      (stdStrict_id k H _) _ (unitRight_equation k H),
    stdMap_mk₂_id k H (stdStrict_id k H _), Category.id_comp _⟩

/-- The cells of the exchange present the braiding. -/
theorem stdMap_braid :
    PrOp.IsCompositeCell ((stdMap k H).app (op ⦋2⦌) (ComposableArrows.mk₂ swapM mulM))
      ((stdMap k H).app (op ⦋2⦌) (ComposableArrows.mk₂ mulM (𝟙 _)))
      (Hom.swap (comodPr k H) (comodPr k H))
      (tensorHom (comodPr k H) (isCocontinuousMultilinear_comodTensor k H))
      (braidingCell (comodPr k H) (isCocontinuousMultilinear_comodTensor k H)) :=
  ⟨_, _, 𝟙 _,
    stdMap_mk₂ k H swap_mul (stdStrict_swapM k H) (stdStrict_mulM k H)
      (stdStrict_mulM k H) _ (braid_equation k H),
    stdMap_mk₂_id k H (stdStrict_mulM k H), Category.id_comp _⟩

end FactorizationHomology.Bridge

end

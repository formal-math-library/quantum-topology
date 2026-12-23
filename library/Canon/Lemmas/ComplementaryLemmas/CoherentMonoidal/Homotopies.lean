import Canon.Lemmas.ComplementaryLemmas.CoherentMonoidal.Diagrams

/-!
# The associator, the unitors and the braiding as homotopies

Let `T` be a tensor product and `e` a unit object of a symmetric monoidal infinity-category with
underlying infinity-category `U`.  The associator, the unitors and the braiding of the homotopy
category of functors to `U` are given by homotopies of maps out of powers of `U`.  Restricted to
maps `p, q, r, s` from any simplicial set `K` to `U` these satisfy the pentagon, the triangle, the
hexagon and symmetry, as transformations up to homotopy.

See more: Lurie, *Higher algebra*, Remark 2.1.2.20 and Remark 2.1.3.4.

## Main definitions and results

* `ComplementaryLemmas.CoherentMonoidal.assocHomotopy`, `leftHomotopy`, `rightHomotopy`, `braidHomotopy`:
  the homotopies.
* `ComplementaryLemmas.CoherentMonoidal.assocAt`, `leftAt`, `rightAt`, `braidAt`: their restrictions.
* `ComplementaryLemmas.CoherentMonoidal.pentagon_assocAt`, `triangle_assocAt`, `hexagon_braidAt`,
  `symmetry_braidAt`: the laws.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory

namespace ComplementaryLemmas.CoherentMonoidal

variable {C : SymmetricMonoidalInfinityCategory.{u}} {K L : SSet.{u}}
  {T : underlyingSSet C ⊗ underlyingSSet C ⟶ underlyingSSet C} (hT : C.IsTensorProduct T)
  {e : (underlying C.proj : SSet.{u}) _⦋0⦌} (he : C.IsUnitObject e)

/-- The associator of diagrams. -/
noncomputable abbrev assocDiagram (p q r : K ⟶ underlyingSSet C) :
    diagramColour (lift (lift p q ≫ T) r ≫ T) ≅ diagramColour (lift p (lift q r ≫ T) ≫ T) :=
  assocOf (tensorIso hT p q) (tensorIso hT (lift p q ≫ T) r) (tensorIso hT q r)
    (tensorIso hT p (lift q r ≫ T))

/-- The associator of diagrams is compatible with restriction. -/
theorem mapHom_assocDiagram (a : L ⟶ K) (p q r : K ⟶ underlyingSSet C)
    {p' q' r' : L ⟶ underlyingSSet C} (hp : a ≫ p = p') (hq : a ≫ q = q') (hr : a ≫ r = r') :
    mapHom (preFunctor a) (assocDiagram hT p q r).hom
      (colour_pre_eq a (by rw [comp_lift_assoc, comp_lift_assoc, hp, hq, hr]))
      (colour_pre_eq a (by rw [comp_lift_assoc, comp_lift_assoc, hp, hq, hr])) =
        (assocDiagram hT p' q' r').hom := by
  subst hp hq hr
  refine (mapHom_assocOf (preFunctor a) _ _ _ _ (colour_pre_eq a rfl) (colour_pre_eq a rfl)
    (colour_pre_eq a rfl) (colour_pre_eq a (comp_lift_assoc _ _ _ _))
    (colour_pre_eq a (comp_lift_assoc _ _ _ _)) _ _).trans ?_
  rw [mapProduct_tensorIso hT a p q rfl rfl,
    mapProduct_tensorIso hT a (lift p q ≫ T) r (comp_lift_assoc _ _ _ _) rfl,
    mapProduct_tensorIso hT a q r rfl rfl,
    mapProduct_tensorIso hT a p (lift q r ≫ T) rfl (comp_lift_assoc _ _ _ _)]

/-- The left unitor of diagrams. -/
noncomputable abbrev leftDiagram (p : K ⟶ underlyingSSet C) :
    diagramColour (lift (SSet.const e) p ≫ T) ≅ diagramColour p :=
  leftOf (unitIso he K) (tensorIso hT (SSet.const e) p)

/-- The right unitor of diagrams. -/
noncomputable abbrev rightDiagram (p : K ⟶ underlyingSSet C) :
    diagramColour (lift p (SSet.const e) ≫ T) ≅ diagramColour p :=
  rightOf (unitIso he K) (tensorIso hT p (SSet.const e))

/-- The braiding of diagrams. -/
noncomputable abbrev braidDiagram (p q : K ⟶ underlyingSSet C) :
    diagramColour (lift p q ≫ T) ≅ diagramColour (lift q p ≫ T) :=
  braidOf (tensorIso hT p q) (tensorIso hT q p)

/-- The left unitor of diagrams is compatible with restriction. -/
theorem mapHom_leftDiagram (a : L ⟶ K) (p : K ⟶ underlyingSSet C) {p' : L ⟶ underlyingSSet C}
    (hp : a ≫ p = p') :
    mapHom (preFunctor a) (leftDiagram hT he p).hom
      (colour_pre_eq a (by rw [comp_lift_assoc, comp_const, hp])) (colour_pre_eq a hp) =
        (leftDiagram hT he p').hom := by
  subst hp
  refine (mapHom_leftOf (preFunctor a) _ _ (colour_pre_eq a (comp_const _ _)) _ _).trans ?_
  rw [mapUnit_unitIso, mapProduct_tensorIso hT a (SSet.const e) p (comp_const _ _) rfl]

/-- The right unitor of diagrams is compatible with restriction. -/
theorem mapHom_rightDiagram (a : L ⟶ K) (p : K ⟶ underlyingSSet C) {p' : L ⟶ underlyingSSet C}
    (hp : a ≫ p = p') :
    mapHom (preFunctor a) (rightDiagram hT he p).hom
      (colour_pre_eq a (by rw [comp_lift_assoc, comp_const, hp])) (colour_pre_eq a hp) =
        (rightDiagram hT he p').hom := by
  subst hp
  refine (mapHom_rightOf (preFunctor a) _ _ (colour_pre_eq a (comp_const _ _)) _ _).trans ?_
  rw [mapUnit_unitIso, mapProduct_tensorIso hT a p (SSet.const e) rfl (comp_const _ _)]

/-- The braiding of diagrams is compatible with restriction. -/
theorem mapHom_braidDiagram (a : L ⟶ K) (p q : K ⟶ underlyingSSet C)
    {p' q' : L ⟶ underlyingSSet C} (hp : a ≫ p = p') (hq : a ≫ q = q') :
    mapHom (preFunctor a) (braidDiagram hT p q).hom
      (colour_pre_eq a (by rw [comp_lift_assoc, hp, hq]))
      (colour_pre_eq a (by rw [comp_lift_assoc, hp, hq])) = (braidDiagram hT p' q').hom := by
  subst hp hq
  refine (mapHom_braidOf (preFunctor a) _ _ (colour_pre_eq a rfl) (colour_pre_eq a rfl) _ _).trans
    ?_
  rw [mapProduct_tensorIso hT a p q rfl rfl, mapProduct_tensorIso hT a q p rfl rfl]

/-- Restriction of the morphism of a homotopy. -/
theorem mapHom_diagramHom (a : L ⟶ K) {p q : K ⟶ underlyingSSet C}
    (h : K ⊗ Δ[1] ⟶ underlyingSSet C) (h₀ : ι₀ ≫ h = p) (h₁ : ι₁ ≫ h = q)
    {p' q' : L ⟶ underlyingSSet C} (e₀ : ι₀ ≫ (a ▷ Δ[1]) ≫ h = p')
    (e₁ : ι₁ ≫ (a ▷ Δ[1]) ≫ h = q') (hp : a ≫ p = p') (hq : a ≫ q = q') :
    mapHom (preFunctor a) (diagramHom h h₀ h₁) (colour_pre_eq a hp) (colour_pre_eq a hq) =
      diagramHom ((a ▷ Δ[1]) ≫ h) e₀ e₁ := by
  rw [mapHom, preFunctor_map_diagramHom a h h₀ h₁ e₀ e₁ (colour_pre_eq a hp) (colour_pre_eq a hq)]
  simp

/-- A homotopy that gives a morphism of diagrams. -/
noncomputable def homotopyOf {p q : K ⟶ underlyingSSet C} (m : diagramColour p ⟶ diagramColour q) :
    K ⊗ Δ[1] ⟶ underlyingSSet C :=
  (exists_diagramHom m).choose

theorem ι₀_homotopyOf {p q : K ⟶ underlyingSSet C} (m : diagramColour p ⟶ diagramColour q) :
    ι₀ ≫ homotopyOf m = p :=
  (exists_diagramHom m).choose_spec.choose

theorem ι₁_homotopyOf {p q : K ⟶ underlyingSSet C} (m : diagramColour p ⟶ diagramColour q) :
    ι₁ ≫ homotopyOf m = q :=
  (exists_diagramHom m).choose_spec.choose_spec.choose

theorem diagramHom_homotopyOf {p q : K ⟶ underlyingSSet C}
    (m : diagramColour p ⟶ diagramColour q) :
    diagramHom (homotopyOf m) (ι₀_homotopyOf m) (ι₁_homotopyOf m) = m :=
  (exists_diagramHom m).choose_spec.choose_spec.choose_spec

/-- Restriction of a homotopy that gives a morphism of diagrams. -/
theorem diagramHom_restrict_homotopyOf (a : L ⟶ K) {p q : K ⟶ underlyingSSet C}
    (m : diagramColour p ⟶ diagramColour q) {p' q' : L ⟶ underlyingSSet C}
    (h₀ : ι₀ ≫ (a ▷ Δ[1]) ≫ homotopyOf m = p') (h₁ : ι₁ ≫ (a ▷ Δ[1]) ≫ homotopyOf m = q')
    (hp : a ≫ p = p') (hq : a ≫ q = q') :
    diagramHom ((a ▷ Δ[1]) ≫ homotopyOf m) h₀ h₁ =
      mapHom (preFunctor a) m (colour_pre_eq a hp) (colour_pre_eq a hq) := by
  refine (mapHom_diagramHom a (homotopyOf m) (ι₀_homotopyOf m) (ι₁_homotopyOf m) h₀ h₁ hp
    hq).symm.trans ?_
  rw [diagramHom_homotopyOf]

variable (C) in
/-- The first of three projections. -/
noncomputable abbrev first :
    underlyingSSet C ⊗ (underlyingSSet C ⊗ underlyingSSet C) ⟶ underlyingSSet C :=
  fst _ _

variable (C) in
/-- The second of three projections. -/
noncomputable abbrev second :
    underlyingSSet C ⊗ (underlyingSSet C ⊗ underlyingSSet C) ⟶ underlyingSSet C :=
  snd _ _ ≫ fst _ _

variable (C) in
/-- The third of three projections. -/
noncomputable abbrev third :
    underlyingSSet C ⊗ (underlyingSSet C ⊗ underlyingSSet C) ⟶ underlyingSSet C :=
  snd _ _ ≫ snd _ _

/-- The associator as a homotopy. -/
noncomputable def assocHomotopy :
    (underlyingSSet C ⊗ (underlyingSSet C ⊗ underlyingSSet C)) ⊗ Δ[1] ⟶ underlyingSSet C :=
  homotopyOf (assocDiagram hT (first C) (second C) (third C)).hom

/-- The homotopy restricts to the associator of all diagrams. -/
theorem diagramHom_assocHomotopy (p q r : K ⟶ underlyingSSet C)
    (h₀ : ι₀ ≫ (lift p (lift q r) ▷ Δ[1]) ≫ assocHomotopy hT = lift (lift p q ≫ T) r ≫ T)
    (h₁ : ι₁ ≫ (lift p (lift q r) ▷ Δ[1]) ≫ assocHomotopy hT = lift p (lift q r ≫ T) ≫ T) :
    diagramHom ((lift p (lift q r) ▷ Δ[1]) ≫ assocHomotopy hT) h₀ h₁ =
      (assocDiagram hT p q r).hom :=
  (diagramHom_restrict_homotopyOf _ _ h₀ h₁ (by simp [comp_lift_assoc])
    (by simp [comp_lift_assoc])).trans
    (mapHom_assocDiagram hT (lift p (lift q r)) _ _ _ (lift_fst _ _) (by simp) (by simp))

/-- The left unitor as a homotopy. -/
noncomputable def leftHomotopy : underlyingSSet C ⊗ Δ[1] ⟶ underlyingSSet C :=
  homotopyOf (leftDiagram hT he (𝟙 (underlyingSSet C))).hom

/-- The right unitor as a homotopy. -/
noncomputable def rightHomotopy : underlyingSSet C ⊗ Δ[1] ⟶ underlyingSSet C :=
  homotopyOf (rightDiagram hT he (𝟙 (underlyingSSet C))).hom

/-- The braiding as a homotopy. -/
noncomputable def braidHomotopy :
    (underlyingSSet C ⊗ underlyingSSet C) ⊗ Δ[1] ⟶ underlyingSSet C :=
  homotopyOf (braidDiagram hT (fst (underlyingSSet C) (underlyingSSet C)) (snd _ _)).hom

/-- The homotopy restricts to the left unitor of all diagrams. -/
theorem diagramHom_leftHomotopy (p : K ⟶ underlyingSSet C)
    (h₀ : ι₀ ≫ (p ▷ Δ[1]) ≫ leftHomotopy hT he = lift (SSet.const e) p ≫ T)
    (h₁ : ι₁ ≫ (p ▷ Δ[1]) ≫ leftHomotopy hT he = p) :
    diagramHom ((p ▷ Δ[1]) ≫ leftHomotopy hT he) h₀ h₁ = (leftDiagram hT he p).hom :=
  (diagramHom_restrict_homotopyOf _ _ h₀ h₁ (by simp [comp_lift_assoc]) (Category.comp_id _)).trans
    (mapHom_leftDiagram hT he p _ (Category.comp_id _))

/-- The homotopy restricts to the right unitor of all diagrams. -/
theorem diagramHom_rightHomotopy (p : K ⟶ underlyingSSet C)
    (h₀ : ι₀ ≫ (p ▷ Δ[1]) ≫ rightHomotopy hT he = lift p (SSet.const e) ≫ T)
    (h₁ : ι₁ ≫ (p ▷ Δ[1]) ≫ rightHomotopy hT he = p) :
    diagramHom ((p ▷ Δ[1]) ≫ rightHomotopy hT he) h₀ h₁ = (rightDiagram hT he p).hom :=
  (diagramHom_restrict_homotopyOf _ _ h₀ h₁ (by simp [comp_lift_assoc]) (Category.comp_id _)).trans
    (mapHom_rightDiagram hT he p _ (Category.comp_id _))

/-- The homotopy restricts to the braiding of all diagrams. -/
theorem diagramHom_braidHomotopy (p q : K ⟶ underlyingSSet C)
    (h₀ : ι₀ ≫ (lift p q ▷ Δ[1]) ≫ braidHomotopy hT = lift p q ≫ T)
    (h₁ : ι₁ ≫ (lift p q ▷ Δ[1]) ≫ braidHomotopy hT = lift q p ≫ T) :
    diagramHom ((lift p q ▷ Δ[1]) ≫ braidHomotopy hT) h₀ h₁ = (braidDiagram hT p q).hom :=
  (diagramHom_restrict_homotopyOf _ _ h₀ h₁ (by simp) (by simp [comp_lift_assoc])).trans
    (mapHom_braidDiagram hT (lift p q) _ _ (lift_fst _ _) (lift_snd _ _))

/-- The associativity of the products of three diagrams. -/
noncomputable def assocAt (p q r : K ⟶ underlyingSSet C) : K ⊗ Δ[1] ⟶ underlyingSSet C :=
  (lift p (lift q r) ▷ Δ[1]) ≫ assocHomotopy hT

theorem ι₀_assocAt (p q r : K ⟶ underlyingSSet C) :
    ι₀ ≫ assocAt hT p q r = lift (lift p q ≫ T) r ≫ T := by
  rw [assocAt, ι₀_comp_assoc, assocHomotopy, ι₀_homotopyOf]
  simp [comp_lift_assoc]

theorem ι₁_assocAt (p q r : K ⟶ underlyingSSet C) :
    ι₁ ≫ assocAt hT p q r = lift p (lift q r ≫ T) ≫ T := by
  rw [assocAt, ι₁_comp_assoc, assocHomotopy, ι₁_homotopyOf]
  simp [comp_lift_assoc]

theorem diagramHom_assocAt (p q r : K ⟶ underlyingSSet C) :
    diagramHom (assocAt hT p q r) (ι₀_assocAt hT p q r) (ι₁_assocAt hT p q r) =
      (assocDiagram hT p q r).hom :=
  diagramHom_assocHomotopy hT p q r _ _

/-- The left unitor at a diagram. -/
noncomputable def leftAt (p : K ⟶ underlyingSSet C) : K ⊗ Δ[1] ⟶ underlyingSSet C :=
  (p ▷ Δ[1]) ≫ leftHomotopy hT he

theorem ι₀_leftAt (p : K ⟶ underlyingSSet C) :
    ι₀ ≫ leftAt hT he p = lift (SSet.const e) p ≫ T := by
  rw [leftAt, ι₀_comp_assoc, leftHomotopy, ι₀_homotopyOf]
  simp [comp_lift_assoc]

theorem ι₁_leftAt (p : K ⟶ underlyingSSet C) : ι₁ ≫ leftAt hT he p = p := by
  rw [leftAt, ι₁_comp_assoc, leftHomotopy, ι₁_homotopyOf, Category.comp_id]

theorem diagramHom_leftAt (p : K ⟶ underlyingSSet C) :
    diagramHom (leftAt hT he p) (ι₀_leftAt hT he p) (ι₁_leftAt hT he p) =
      (leftDiagram hT he p).hom :=
  diagramHom_leftHomotopy hT he p _ _

/-- The right unitor at a diagram. -/
noncomputable def rightAt (p : K ⟶ underlyingSSet C) : K ⊗ Δ[1] ⟶ underlyingSSet C :=
  (p ▷ Δ[1]) ≫ rightHomotopy hT he

theorem ι₀_rightAt (p : K ⟶ underlyingSSet C) :
    ι₀ ≫ rightAt hT he p = lift p (SSet.const e) ≫ T := by
  rw [rightAt, ι₀_comp_assoc, rightHomotopy, ι₀_homotopyOf]
  simp [comp_lift_assoc]

theorem ι₁_rightAt (p : K ⟶ underlyingSSet C) : ι₁ ≫ rightAt hT he p = p := by
  rw [rightAt, ι₁_comp_assoc, rightHomotopy, ι₁_homotopyOf, Category.comp_id]

theorem diagramHom_rightAt (p : K ⟶ underlyingSSet C) :
    diagramHom (rightAt hT he p) (ι₀_rightAt hT he p) (ι₁_rightAt hT he p) =
      (rightDiagram hT he p).hom :=
  diagramHom_rightHomotopy hT he p _ _

/-- The exchange of the factors of a product of two diagrams. -/
noncomputable def braidAt (p q : K ⟶ underlyingSSet C) : K ⊗ Δ[1] ⟶ underlyingSSet C :=
  (lift p q ▷ Δ[1]) ≫ braidHomotopy hT

theorem ι₀_braidAt (p q : K ⟶ underlyingSSet C) : ι₀ ≫ braidAt hT p q = lift p q ≫ T := by
  rw [braidAt, ι₀_comp_assoc, braidHomotopy, ι₀_homotopyOf]
  simp

theorem ι₁_braidAt (p q : K ⟶ underlyingSSet C) : ι₁ ≫ braidAt hT p q = lift q p ≫ T := by
  rw [braidAt, ι₁_comp_assoc, braidHomotopy, ι₁_homotopyOf]
  simp [comp_lift_assoc]

theorem diagramHom_braidAt (p q : K ⟶ underlyingSSet C) :
    diagramHom (braidAt hT p q) (ι₀_braidAt hT p q) (ι₁_braidAt hT p q) =
      (braidDiagram hT p q).hom :=
  diagramHom_braidHomotopy hT p q _ _

/-- **The pentagon**, for homotopies of maps out of any simplicial set. -/
theorem pentagon_assocAt (p q r s : K ⟶ underlyingSSet C) :
    diagramHom (lift (assocAt hT p q r) (fst K Δ[1] ≫ s) ≫ T)
        (by rw [comp_lift_assoc, ι₀_assocAt, ι₀_fst_assoc])
        (by rw [comp_lift_assoc, ι₁_assocAt, ι₁_fst_assoc]) ≫
      diagramHom (assocAt hT p (lift q r ≫ T) s) (ι₀_assocAt hT _ _ _) (ι₁_assocAt hT _ _ _) ≫
        diagramHom (lift (fst K Δ[1] ≫ p) (assocAt hT q r s) ≫ T)
          (by rw [comp_lift_assoc, ι₀_assocAt, ι₀_fst_assoc])
          (by rw [comp_lift_assoc, ι₁_assocAt, ι₁_fst_assoc]) =
      diagramHom (assocAt hT (lift p q ≫ T) r s) (ι₀_assocAt hT _ _ _) (ι₁_assocAt hT _ _ _) ≫
        diagramHom (assocAt hT p q (lift r s ≫ T)) (ι₀_assocAt hT _ _ _) (ι₁_assocAt hT _ _ _) := by
  rw [← mulHom_diagramHom hT (assocAt hT p q r) (fst K Δ[1] ≫ s) (ι₀_assocAt hT p q r)
    (ι₁_assocAt hT p q r) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _),
    ← mulHom_diagramHom hT (fst K Δ[1] ≫ p) (assocAt hT q r s) (ι₀_fst_assoc _ _)
      (ι₁_fst_assoc _ _) (ι₀_assocAt hT q r s) (ι₁_assocAt hT q r s), diagramHom_fst,
    diagramHom_fst]
  simp only [diagramHom_assocAt]
  exact (diagramProducts hT K).pentagon p q r s

/-- **The triangle**, for homotopies of maps out of any simplicial set. -/
theorem triangle_assocAt (p q : K ⟶ underlyingSSet C) :
    diagramHom (assocAt hT p (SSet.const e) q) (ι₀_assocAt hT _ _ _) (ι₁_assocAt hT _ _ _) ≫
        diagramHom (lift (fst K Δ[1] ≫ p) (leftAt hT he q) ≫ T)
          (by rw [comp_lift_assoc, ι₀_leftAt, ι₀_fst_assoc])
          (by rw [comp_lift_assoc, ι₁_leftAt, ι₁_fst_assoc]) =
      diagramHom (lift (rightAt hT he p) (fst K Δ[1] ≫ q) ≫ T)
        (by rw [comp_lift_assoc, ι₀_rightAt, ι₀_fst_assoc])
        (by rw [comp_lift_assoc, ι₁_rightAt, ι₁_fst_assoc]) := by
  rw [← mulHom_diagramHom hT (fst K Δ[1] ≫ p) (leftAt hT he q) (ι₀_fst_assoc _ _)
      (ι₁_fst_assoc _ _) (ι₀_leftAt hT he q) (ι₁_leftAt hT he q),
    ← mulHom_diagramHom hT (rightAt hT he p) (fst K Δ[1] ≫ q) (ι₀_rightAt hT he p)
      (ι₁_rightAt hT he p) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _), diagramHom_fst, diagramHom_fst,
    diagramHom_assocAt, diagramHom_leftAt, diagramHom_rightAt]
  exact (diagramProducts hT K).triangle (unitIso he K) p q

/-- **The hexagon**, for homotopies of maps out of any simplicial set. -/
theorem hexagon_braidAt (p q r : K ⟶ underlyingSSet C) :
    diagramHom (assocAt hT p q r) (ι₀_assocAt hT _ _ _) (ι₁_assocAt hT _ _ _) ≫
        diagramHom (braidAt hT p (lift q r ≫ T)) (ι₀_braidAt hT _ _) (ι₁_braidAt hT _ _) ≫
          diagramHom (assocAt hT q r p) (ι₀_assocAt hT _ _ _) (ι₁_assocAt hT _ _ _) =
      diagramHom (lift (braidAt hT p q) (fst K Δ[1] ≫ r) ≫ T)
          (by rw [comp_lift_assoc, ι₀_braidAt, ι₀_fst_assoc])
          (by rw [comp_lift_assoc, ι₁_braidAt, ι₁_fst_assoc]) ≫
        diagramHom (assocAt hT q p r) (ι₀_assocAt hT _ _ _) (ι₁_assocAt hT _ _ _) ≫
          diagramHom (lift (fst K Δ[1] ≫ q) (braidAt hT p r) ≫ T)
            (by rw [comp_lift_assoc, ι₀_braidAt, ι₀_fst_assoc])
            (by rw [comp_lift_assoc, ι₁_braidAt, ι₁_fst_assoc]) := by
  rw [← mulHom_diagramHom hT (braidAt hT p q) (fst K Δ[1] ≫ r) (ι₀_braidAt hT p q)
      (ι₁_braidAt hT p q) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _),
    ← mulHom_diagramHom hT (fst K Δ[1] ≫ q) (braidAt hT p r) (ι₀_fst_assoc _ _)
      (ι₁_fst_assoc _ _) (ι₀_braidAt hT p r) (ι₁_braidAt hT p r), diagramHom_fst, diagramHom_fst]
  simp only [diagramHom_assocAt, diagramHom_braidAt]
  exact (diagramProducts hT K).hexagon p q r

/-- Two exchanges cancel, for homotopies of maps out of any simplicial set. -/
theorem symmetry_braidAt (p q : K ⟶ underlyingSSet C) :
    diagramHom (braidAt hT p q) (ι₀_braidAt hT _ _) (ι₁_braidAt hT _ _) ≫
      diagramHom (braidAt hT q p) (ι₀_braidAt hT _ _) (ι₁_braidAt hT _ _) =
        𝟙 (diagramColour (lift p q ≫ T)) := by
  rw [diagramHom_braidAt, diagramHom_braidAt]
  exact (diagramProducts hT K).symmetry p q

end ComplementaryLemmas.CoherentMonoidal

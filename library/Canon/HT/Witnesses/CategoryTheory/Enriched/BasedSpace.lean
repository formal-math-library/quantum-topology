import Canon.CategoryTheory.Enriched.BasedSpace
import Mathlib.CategoryTheory.Adjunction.Unique

open CategoryTheory MonoidalCategory Opposite

namespace HT.Witnesses.CategoryTheory.Enriched.BasedSpace

open CategoryTheory.EnrichedDiagram

/-- The one object of `BG`. -/
structure BG (G : Type) : Type where
  /-- The object `∗`. -/
  star ::

variable (G : Type) [Group G]

/-- A group as a one-object `Type`-category: `BG(∗, ∗) = G`, `(g, h) ↦ g h`. -/
instance : EnrichedCategory (Type) (BG G) where
  Hom _ _ := G
  id _ := ↾fun _ => 1
  comp _ _ _ := ↾fun p => p.1 * p.2
  id_comp _ _ := by ext g; exact one_mul g
  comp_id _ _ := by ext g; exact mul_one g
  assoc _ _ _ _ := by ext ⟨g, h, k⟩; exact mul_assoc g h k

variable {G}

/-- The right action `z · g` of a right `G`-set. -/
abbrev smul (X : EnrichedDiagram (Type) (BG G)) (z : X.obj .star) (g : G) : X.obj .star :=
  X.act .star .star (z, g)

theorem smul_one (X : EnrichedDiagram (Type) (BG G)) (z : X.obj .star) : smul X z 1 = z :=
  ConcreteCategory.congr_hom (X.act_id .star) ((z, PUnit.unit) : X.obj .star × PUnit)

theorem smul_smul (X : EnrichedDiagram (Type) (BG G)) (z : X.obj .star) (g h : G) :
    smul X (smul X z g) h = smul X z (g * h) :=
  (ConcreteCategory.congr_hom (X.act_comp .star .star .star)
    ((z, g, h) : X.obj .star × G × G)).symm

/-- A morphism of right `G`-sets from an equivariant map. -/
def mkHom {X Y : EnrichedDiagram (Type) (BG G)} (f : X.obj .star → Y.obj .star)
    (hf : ∀ z g, f (smul X z g) = smul Y (f z) g) : X ⟶ Y where
  app _ := ↾f
  comm _ _ := by ext ⟨z, g⟩; exact hf z g

/-- An isomorphism of right `G`-sets from an equivariant bijection. -/
def mkIso {X Y : EnrichedDiagram (Type) (BG G)} (e : X.obj .star ≃ Y.obj .star)
    (he : ∀ z g, e (smul X z g) = smul Y (e z) g) : X ≅ Y where
  hom := mkHom e he
  inv := mkHom e.symm fun z g => by
    rw [Equiv.symm_apply_eq, he, Equiv.apply_symm_apply]
  hom_inv_id := by ext _ z; exact e.symm_apply_apply z
  inv_hom_id := by ext _ z; exact e.apply_symm_apply z

section Free

variable (G)

/-- The free right `G`-set `P × G` on a family `P` over the object of `BG`. -/
def freeObj (P : Discrete (BG G) ⥤ Type) : EnrichedDiagram (Type) (BG G) where
  obj b := P.obj ⟨b⟩ × G
  act _ _ := ↾fun q => (q.1.1, q.1.2 * q.2)
  act_id _ := by
    ext ⟨⟨p, g⟩, _⟩
    · rfl
    · exact mul_one g
  act_comp _ _ _ := by
    ext ⟨⟨p, g⟩, h, k⟩
    · rfl
    · exact (mul_assoc g h k).symm

/-- The free functor `F : Type^{ob BG} → Type^{BG}`, `P ↦ P × G`. -/
def free : (Discrete (BG G) ⥤ Type) ⥤ EnrichedDiagram (Type) (BG G) where
  obj := freeObj G
  map τ := mkHom (X := freeObj G _) (Y := freeObj G _) (fun q => (τ.app ⟨.star⟩ q.1, q.2))
    fun _ _ => rfl

/-- `F ⊣ U`: a map `P × G → Y` of right `G`-sets is determined by its restriction to `P × 1`. -/
def freeAdj : free G ⊣ forget (Type) (BG G) :=
  Adjunction.mkOfHomEquiv
    { homEquiv P Y :=
        { toFun f := Discrete.natTrans fun a => ↾fun p => Hom.app f a.as (p, 1)
          invFun τ := mkHom (X := freeObj G P) (fun q => smul Y (τ.app ⟨.star⟩ q.1) q.2)
            fun q g => (smul_smul Y _ _ _).symm
          left_inv f := by
            ext a ⟨p, g⟩
            have h := ConcreteCategory.congr_hom (Hom.comm f a a)
              (((p, 1), g) : (P.obj ⟨a⟩ × G) × G)
            exact h.symm.trans (congrArg (Hom.app f a) (Prod.ext rfl (one_mul g)))
          right_inv τ := by
            ext ⟨a⟩ p
            exact smul_one Y _ }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

instance : (forget (Type) (BG G)).IsRightAdjoint := ⟨_, ⟨freeAdj G⟩⟩

end Free

section Transport

variable {D : Type*} [Category D] (C C' : Comonad D) (e : (C : D ⥤ D) ≅ C') (X : D)

/-- Iterates of isomorphic comonads are isomorphic: `Cⁿ X ≅ C'ⁿ X`. -/
def barIso : (n : ℕ) → C.barObj X n ≅ C'.barObj X n
  | 0 => Iso.refl _
  | n + 1 => e.app (C.barObj X n) ≪≫ (C' : D ⥤ D).mapIso (barIso n)

variable {C C' e}

/-- The isomorphism of iterates intertwines the faces, if `e` is compatible with the counits. -/
theorem barIso_face (hε : ∀ Y, e.hom.app Y ≫ C'.ε.app Y = C.ε.app Y) :
    ∀ (k : ℕ) (i : Fin (k + 1)),
      C.barFace X k i ≫ (barIso C C' e X k).hom = (barIso C C' e X (k + 1)).hom ≫ C'.barFace X k i
  | k, ⟨0, hk⟩ => by
    have h0 : C.barFace X k ⟨0, hk⟩ = C.ε.app (C.barObj X k) := by cases k <;> rfl
    have h0' : C'.barFace X k ⟨0, hk⟩ = C'.ε.app (C'.barObj X k) := by cases k <;> rfl
    rw [h0, h0']
    change _ = (e.hom.app _ ≫ (C' : D ⥤ D).map _) ≫ C'.ε.app _
    rw [Category.assoc, C'.ε.naturality, ← Category.assoc, hε]
    rfl
  | k + 1, ⟨i + 1, h⟩ => by
    change (C : D ⥤ D).map _ ≫ e.hom.app _ ≫ (C' : D ⥤ D).map _ =
      (e.hom.app _ ≫ (C' : D ⥤ D).map _) ≫ (C' : D ⥤ D).map _
    rw [e.hom.naturality_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      barIso_face hε k ⟨i, by omega⟩]
  | 0, ⟨_ + 1, h⟩ => absurd h (by omega)

/-- The isomorphism of iterates intertwines the degeneracies, if `e` is compatible with the
comultiplications. -/
theorem barIso_degeneracy (hδ : ∀ Y, C.δ.app Y ≫ (C : D ⥤ D).map (e.hom.app Y) ≫
      e.hom.app ((C' : D ⥤ D).obj Y) = e.hom.app Y ≫ C'.δ.app Y) :
    ∀ (k : ℕ) (j : Fin (k + 1)), C.barDegeneracy X k j ≫ (barIso C C' e X (k + 2)).hom =
      (barIso C C' e X (k + 1)).hom ≫ C'.barDegeneracy X k j
  | k, ⟨0, hk⟩ => by
    have h0 : C.barDegeneracy X k ⟨0, hk⟩ = C.δ.app (C.barObj X k) := by cases k <;> rfl
    have h0' : C'.barDegeneracy X k ⟨0, hk⟩ = C'.δ.app (C'.barObj X k) := by cases k <;> rfl
    rw [h0, h0']
    change C.δ.app _ ≫ e.hom.app _ ≫ (C' : D ⥤ D).map (e.hom.app _ ≫ (C' : D ⥤ D).map _) =
      (e.hom.app _ ≫ (C' : D ⥤ D).map _) ≫ C'.δ.app _
    have key := congrArg (· ≫ (C' : D ⥤ D).map ((C' : D ⥤ D).map (barIso C C' e X k).hom))
      (hδ (C.barObj X k))
    simp only [Category.assoc] at key
    rw [Functor.map_comp, ← e.hom.naturality_assoc, key, Category.assoc]
    congr 1
    exact (C'.δ.naturality _).symm
  | k + 1, ⟨j + 1, h⟩ => by
    change (C : D ⥤ D).map _ ≫ e.hom.app _ ≫ (C' : D ⥤ D).map _ =
      (e.hom.app _ ≫ (C' : D ⥤ D).map _) ≫ (C' : D ⥤ D).map _
    rw [e.hom.naturality_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      barIso_degeneracy hδ k ⟨j, by omega⟩]
  | 0, ⟨_ + 1, h⟩ => absurd h (by omega)

end Transport

theorem cons_succAbove_zero {M : Type*} {n : ℕ} (g : M) (F : Fin (n + 1) → M)
    (i : Fin (n + 1)) :
    (Fin.cons g F : Fin (n + 2) → M) (i.succ.succAbove 0) = g := by
  simp

theorem cons_succAbove_succ {M : Type*} {n : ℕ} (g : M) (F : Fin (n + 1) → M)
    (i : Fin (n + 1)) (j : Fin n) :
    (Fin.cons g F : Fin (n + 2) → M) (i.succ.succAbove j.succ) = F (i.succAbove j) := by
  simp

theorem cons_predAbove_succ {M : Type*} {n : ℕ} (g : M) (F : Fin n → M) (i : Fin n)
    (m : Fin (n + 1)) :
    (Fin.cons g F : Fin (n + 1) → M) (i.succ.predAbove m.succ) = F (i.predAbove m) := by
  simp

section Bar

variable (X : EnrichedDiagram (Type) (BG G))

/-- The comonad `FU` of the explicit adjunction `freeAdj`. -/
abbrev cm : Comonad (EnrichedDiagram (Type) (BG G)) := (freeAdj G).toComonad

/-- Level `n` of the bar resolution in homogeneous coordinates: `X × Gⁿ⁺¹`, diagonal action. -/
def barLevel (n : ℕ) : EnrichedDiagram (Type) (BG G) where
  obj _ := X.obj .star × (Fin (n + 1) → G)
  act _ _ := ↾fun q => (smul X q.1.1 q.2, fun j => q.1.2 j * q.2)
  act_id _ := by
    ext ⟨⟨z, v⟩, _⟩
    · exact smul_one X z
    · exact mul_one (v _)
  act_comp _ _ _ := by
    ext ⟨⟨z, v⟩, g, h⟩
    · exact (smul_smul X z g h).symm
    · exact (mul_assoc (v _) g h).symm

/-- The bar resolution in homogeneous coordinates: `[n] ↦ X × Gⁿ⁺¹`, `θ` acting on the
coordinates by precomposition. -/
def barSimplicial : SimplicialObject (EnrichedDiagram (Type) (BG G)) where
  obj n := barLevel X n.unop.len
  map θ := mkHom (X := barLevel X _) (Y := barLevel X _)
    (fun q => (q.1, q.2 ∘ θ.unop.toOrderHom)) fun _ _ => rfl
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `(FU)ᵏ X → X × Gᵏ`: `(z, g₁, …, gₖ) ↦ (z g₁ ⋯ gₖ, (gₖ, gₖ₋₁ gₖ, …, g₁ ⋯ gₖ))`. -/
def flat : (k : ℕ) → ((cm (G := G)).barObj X k).obj .star → X.obj .star × (Fin k → G)
  | 0, z => (z, Fin.elim0)
  | k + 1, q => (smul X (flat k q.1).1 q.2, Fin.cons q.2 fun j => (flat k q.1).2 j * q.2)

/-- `X × Gᵏ → (FU)ᵏ X`, inverse to `flat`. -/
def unflat : (k : ℕ) → X.obj .star × (Fin k → G) → ((cm (G := G)).barObj X k).obj .star
  | 0, p => p.1
  | k + 1, p => ((unflat k (smul X p.1 (p.2 0)⁻¹, fun j => p.2 j.succ * (p.2 0)⁻¹)), p.2 0)

theorem flat_unflat : ∀ (k : ℕ) (p : X.obj .star × (Fin k → G)), flat X k (unflat X k p) = p
  | 0, p => Prod.ext rfl (funext fun j => j.elim0)
  | k + 1, p => by
    simp only [flat, unflat, flat_unflat k]
    refine Prod.ext ?_ (funext fun j => Fin.cases ?_ (fun j => ?_) j)
    · rw [smul_smul, inv_mul_cancel, smul_one]
    · rfl
    · simp

theorem unflat_flat : ∀ (k : ℕ) (b : ((cm (G := G)).barObj X k).obj .star),
    unflat X k (flat X k b) = b
  | 0, _ => rfl
  | k + 1, ⟨b, g⟩ => by
    simp only [flat, unflat, Fin.cons_zero, Fin.cons_succ, smul_smul, mul_inv_cancel, smul_one,
      mul_inv_cancel_right]
    exact congrArg (·, g) (unflat_flat k b)

/-- `(FU)ⁿ⁺¹ X ≅ X × Gⁿ⁺¹`, equivariantly. -/
def flatIso (n : ℕ) : (cm (G := G)).barObj X (n + 1) ≅ barLevel X n :=
  mkIso (Y := barLevel X n) ⟨flat X (n + 1), unflat X (n + 1), unflat_flat X _, flat_unflat X _⟩
    fun ⟨b, g⟩ m => by
      refine Prod.ext (smul_smul X _ g m).symm (funext fun j => Fin.cases rfl (fun j => ?_) j)
      exact (mul_assoc _ g m).symm

theorem flat_face : ∀ (k : ℕ) (i : Fin (k + 1)) (b : ((cm (G := G)).barObj X (k + 1)).obj .star),
    flat X k (Hom.app ((cm (G := G)).barFace X k i) .star b) =
      ((flat X (k + 1) b).1, (flat X (k + 1) b).2 ∘ i.succAbove)
  | 0, ⟨0, _⟩, ⟨z, g⟩ => Prod.ext rfl (funext fun j => j.elim0)
  | k + 1, ⟨0, _⟩, ⟨⟨b, g'⟩, g⟩ => by
    change flat X (k + 1) (b, g' * g) = _
    simp only [flat]
    refine Prod.ext (smul_smul X _ g' g).symm (funext fun j => Fin.cases ?_ (fun j => ?_) j)
    · rfl
    · simp [mul_assoc]
  | k + 1, ⟨i + 1, h⟩, ⟨b, g⟩ => by
    change flat X (k + 1) (Hom.app ((cm (G := G)).barFace X k ⟨i, by omega⟩) .star b, g) = _
    have ih := flat_face k ⟨i, by omega⟩ b
    simp only [flat] at ih ⊢
    rw [ih]
    refine Prod.ext rfl (funext fun j => ?_)
    dsimp only [Function.comp_apply]
    refine Fin.cases ?_ (fun j => ?_) j
    · exact (cons_succAbove_zero g _ (⟨i, by omega⟩ : Fin (k + 1))).symm
    · show (Fin.cons g (fun j => (flat X (k + 1) b).2 (Fin.succAbove ⟨i, by omega⟩ j) * g) :
          Fin (k + 1) → G) j.succ =
        (Fin.cons g (fun j => (flat X (k + 1) b).2 j * g) : Fin (k + 2) → G)
          (Fin.succAbove ⟨i + 1, h⟩ j.succ)
      generalize (flat X (k + 1) b).2 = F
      rw [show (⟨i + 1, h⟩ : Fin (k + 1 + 1)) = Fin.succ ⟨i, by omega⟩ from rfl,
        cons_succAbove_succ g _ (⟨i, by omega⟩ : Fin (k + 1)) j]
      rfl
  | 0, ⟨_ + 1, h⟩, _ => absurd h (by omega)

theorem flat_degeneracy : ∀ (k : ℕ) (j : Fin (k + 1))
    (b : ((cm (G := G)).barObj X (k + 1)).obj .star),
    flat X (k + 2) (Hom.app ((cm (G := G)).barDegeneracy X k j) .star b) =
      ((flat X (k + 1) b).1, (flat X (k + 1) b).2 ∘ j.predAbove)
  | k, ⟨0, hk⟩, ⟨b, g⟩ => by
    have h0 : (cm (G := G)).barDegeneracy X k ⟨0, hk⟩ =
        (cm (G := G)).δ.app ((cm (G := G)).barObj X k) := by cases k <;> rfl
    rw [h0]
    change flat X (k + 2) ((b, 1), g) = _
    simp only [flat]
    refine Prod.ext (by rw [smul_one]) (funext fun m => Fin.cases ?_ (fun m => ?_) m)
    · rfl
    · refine Fin.cases ?_ (fun l => ?_) m
      · simp
      · simp
  | k + 1, ⟨j + 1, h⟩, ⟨b, g⟩ => by
    have ih := flat_degeneracy k ⟨j, by omega⟩ b
    show (smul X (flat X (k + 2)
          (Hom.app ((cm (G := G)).barDegeneracy X k ⟨j, by omega⟩) .star b)).1 g,
        Fin.cons g fun m => (flat X (k + 2)
          (Hom.app ((cm (G := G)).barDegeneracy X k ⟨j, by omega⟩) .star b)).2 m * g) =
      (smul X (flat X (k + 1) b).1 g,
        (Fin.cons g fun m => (flat X (k + 1) b).2 m * g) ∘ Fin.predAbove ⟨j + 1, h⟩)
    rw [ih]
    refine Prod.ext rfl (funext fun m => ?_)
    dsimp only [Function.comp_apply]
    refine Fin.cases ?_ (fun m => ?_) m
    · rfl
    · generalize (flat X (k + 1) b).2 = F
      rw [show (⟨j + 1, h⟩ : Fin (k + 1 + 1)) = Fin.succ ⟨j, by omega⟩ from rfl,
        cons_predAbove_succ g _ (⟨j, by omega⟩ : Fin (k + 1)) m]
      rfl
  | 0, ⟨_ + 1, h⟩, _ => absurd h (by omega)

theorem flatIso_face (n : ℕ) (k : Fin (n + 2)) :
    (cm (G := G)).barFace X (n + 1) k ≫ (flatIso X n).hom =
      (flatIso X (n + 1)).hom ≫ (barSimplicial X).δ k :=
  hom_ext fun _ => by ext b; exact flat_face X (n + 1) k b

theorem flatIso_degeneracy (n : ℕ) (k : Fin (n + 1)) :
    (cm (G := G)).barDegeneracy X n k ≫ (flatIso X (n + 1)).hom =
      (flatIso X n).hom ≫ (barSimplicial X).σ k :=
  hom_ext fun _ => by ext b; exact flat_degeneracy X n k b

end Bar

section Model

variable (G)

/-- Restriction along the identity of `BG` is isomorphic to the identity functor. -/
def restrictionIdIso :
    𝟭 (EnrichedDiagram (Type) (BG G)) ≅ restriction (EnrichedFunctor.id (Type) (BG G)) :=
  NatIso.ofComponents
    (fun Y => mkIso (Y := (restriction (EnrichedFunctor.id (Type) (BG G))).obj Y) (Equiv.refl _)
      fun _ _ => rfl)
    fun _ => rfl

instance : (restriction (EnrichedFunctor.id (Type) (BG G))).IsRightAdjoint :=
  Functor.isRightAdjoint_of_iso (restrictionIdIso G)

/-- The chosen comonad `FU` of `Canon` is isomorphic to the explicit one, `cm`. -/
noncomputable def comonadIso :
    (freeComonad (Type) (BG G)).toFunctor ≅ (cm (G := G)).toFunctor :=
  Functor.isoWhiskerLeft (forget (Type) (BG G))
    (Adjunction.leftAdjointUniq (Adjunction.ofIsRightAdjoint _) (freeAdj G))

theorem comonadIso_ε (Y : EnrichedDiagram (Type) (BG G)) :
    (comonadIso G).hom.app Y ≫ (cm (G := G)).ε.app Y = (freeComonad (Type) (BG G)).ε.app Y :=
  Adjunction.leftAdjointUniq_hom_app_counit (Adjunction.ofIsRightAdjoint (forget (Type) (BG G)))
    (freeAdj G) Y

theorem comonadIso_δ (Y : EnrichedDiagram (Type) (BG G)) :
    (freeComonad (Type) (BG G)).δ.app Y ≫
        (freeComonad (Type) (BG G)).toFunctor.map ((comonadIso G).hom.app Y) ≫
        (comonadIso G).hom.app ((cm (G := G)).toFunctor.obj Y) =
      (comonadIso G).hom.app Y ≫ (cm (G := G)).δ.app Y := by
  let adj₁ := Adjunction.ofIsRightAdjoint (forget (Type) (BG G))
  let u := (Adjunction.leftAdjointUniq adj₁ (freeAdj G)).hom
  have h := u.naturality ((freeAdj G).unit.app ((forget (Type) (BG G)).obj Y))
  have h₂ := congrArg (fun f => (Functor.leftAdjoint (forget (Type) (BG G))).map f ≫ u.app _)
    (Adjunction.unit_leftAdjointUniq_hom_app adj₁ (freeAdj G) ((forget (Type) (BG G)).obj Y))
  simp only [Functor.map_comp, Category.assoc] at h₂
  exact h₂.trans h

variable {G} (X : EnrichedDiagram (Type) (BG G))

/-- `X × Gⁿ⁺¹ ≅ (FU)ⁿ⁺¹ X` for the chosen comonad `FU`. -/
noncomputable def levelIso (n : ℕ) :
    (barSimplicial X).obj (op (SimplexCategory.mk n)) ≅
      (freeComonad (Type) (BG G)).barObj X (n + 1) :=
  (flatIso X n).symm ≪≫ (barIso _ _ (comonadIso G) X (n + 1)).symm

theorem levelIso_δ (n : ℕ) (k : Fin (n + 2)) :
    (barSimplicial X).δ k = (levelIso X (n + 1)).hom ≫
      (freeComonad (Type) (BG G)).barFace X (n + 1) k ≫ (levelIso X n).inv := by
  change _ = (flatIso X (n + 1)).inv ≫ (barIso _ _ (comonadIso G) X (n + 2)).inv ≫
    (freeComonad (Type) (BG G)).barFace X (n + 1) k ≫ (barIso _ _ (comonadIso G) X (n + 1)).hom ≫
      (flatIso X n).hom
  rw [reassoc_of% (barIso_face X (comonadIso_ε G) (n + 1) k), Iso.inv_hom_id_assoc,
    flatIso_face]
  exact (Iso.inv_hom_id_assoc _ _).symm

theorem levelIso_σ (n : ℕ) (k : Fin (n + 1)) :
    (barSimplicial X).σ k = (levelIso X n).hom ≫
      (freeComonad (Type) (BG G)).barDegeneracy X n k ≫ (levelIso X (n + 1)).inv := by
  change _ = (flatIso X n).inv ≫ (barIso _ _ (comonadIso G) X (n + 1)).inv ≫
    (freeComonad (Type) (BG G)).barDegeneracy X n k ≫
      (barIso _ _ (comonadIso G) X (n + 2)).hom ≫ (flatIso X (n + 1)).hom
  rw [reassoc_of% (barIso_degeneracy X (comonadIso_δ G) n k), Iso.inv_hom_id_assoc,
    flatIso_degeneracy]
  exact (Iso.inv_hom_id_assoc _ _).symm

/-- `B_•(id, BG, X)`: the bar resolution of a right `G`-set `X`, `L_id` of `[n] ↦ X × Gⁿ⁺¹`. -/
noncomputable def twoSidedBar : TwoSidedBar (EnrichedFunctor.id (Type) (BG G)) X where
  toSimplicial := barSimplicial X ⋙ leftInduction (EnrichedFunctor.id (Type) (BG G))
  iso n := (leftInduction (EnrichedFunctor.id (Type) (BG G))).mapIso (levelIso X n)
  δ_eq n k := by
    change (leftInduction _).map ((barSimplicial X).δ k) = (leftInduction _).map _ ≫
      (leftInduction _).map _ ≫ (leftInduction _).map _
    rw [← Functor.map_comp, ← Functor.map_comp, ← levelIso_δ]
  σ_eq n k := by
    change (leftInduction _).map ((barSimplicial X).σ k) = (leftInduction _).map _ ≫
      (leftInduction _).map _ ≫ (leftInduction _).map _
    rw [← Functor.map_comp, ← Functor.map_comp, ← levelIso_σ]

variable (G)

/-- The right regular `G`-set: `G` acting on itself by right multiplication. -/
def regular : EnrichedDiagram (Type) (BG G) where
  obj _ := G
  act _ _ := ↾fun q => q.1 * q.2
  act_id _ := by ext ⟨g, _⟩; exact mul_one g
  act_comp _ _ _ := by ext ⟨g, h, k⟩; exact (mul_assoc g h k).symm

/-- The model: the bar resolution `B_•(id, BG, G)` of the right regular `G`-set, at
`G = ℤ` (multiplicatively); `B_n = ℤ × ℤⁿ⁺¹` in homogeneous coordinates.
See more: Schwede, Symmetric spectra, p. 434 (the two-sided bar construction `B_•(α, J, X)`).
Catalogue: ht-con-two-sided-bar-construction-7. -/
noncomputable def barInt :
    TwoSidedBar (EnrichedFunctor.id (Type) (BG (Multiplicative ℤ))) (regular (Multiplicative ℤ)) :=
  twoSidedBar _

end Model

end HT.Witnesses.CategoryTheory.Enriched.BasedSpace

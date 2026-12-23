import Canon.AlgebraicTopology.SimplicialCategory.Diagrams
import Canon.AlgebraicTopology.SimplicialCategory.Diagrams.Sanity
import Mathlib.AlgebraicTopology.SimplicialNerve

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalRightAction Simplicial
open CategoryTheory.SimplicialCategory (LeftModule)

namespace HT.Witnesses.AlgebraicTopology.SimplicialCategory.Diagrams

/-- The simplicial thickening `ℭ[Δ²]` of `Fin 3`. -/
abbrev Thick2 := SimplicialThickening (Fin 3)

/-- The simplicial thickening `ℭ[Δ⁰]` of `Fin 1`, the terminal simplicial category. -/
abbrev Thick0 := SimplicialThickening (Fin 1)

/-- The free `ℭ[Δ²]`-diagram `F_0 Δ[1]` in `SSet`, `j ↦ Δ[1] × ℭ[Δ²](0, j)`, acted on by
composition in `ℭ[Δ²]`. -/
noncomputable def freeDiagram : LeftModule Thick2 SSet.{0} :=
  (LeftModule.free SSet.{0} (⟨0⟩ : Thick2)).obj Δ[1]

/-- The edge `0 → 1` of `ℭ[Δ²]`, the path `{0, 1}`. -/
def edge01 : (⟨0⟩ : Thick2) ⟶ ⟨1⟩ where
  I := {0, 1}
  left_le k hk := by rcases hk with rfl | rfl <;> decide
  le_right k hk := by rcases hk with rfl | rfl <;> decide

/-- Precomposition with the edge `0 → 1`: the map of free `ℭ[Δ²]`-diagrams `F_1 𝟙 → F_0 𝟙`
corresponding to the vertex `{0, 1}` of `[F_0 𝟙]_1 = 𝟙 × ℭ[Δ²](0, 1)`. -/
noncomputable def precompEdge :
    LeftModule.Hom ((LeftModule.free SSet.{0} (⟨1⟩ : Thick2)).obj (𝟙_ SSet))
      ((LeftModule.free SSet.{0} (⟨0⟩ : Thick2)).obj (𝟙_ SSet)) :=
  LeftModule.freeLift (X := (LeftModule.free SSet.{0} (⟨0⟩ : Thick2)).obj (𝟙_ SSet))
    (eHomEquiv SSet edge01 ≫ (λ_ _).inv)

section Bar

/-- `ℭ[Δ⁰]` has a single object. -/
instance : Unique Thick0 where
  default := ⟨0⟩
  uniq a := congrArg SimplicialThickening.mk (Subsingleton.elim a.as 0)

/-- The hom-categories of `ℭ[Δ⁰]` are subsingletons. -/
instance (i j : Thick0) : Subsingleton (i ⟶ j) :=
  ⟨fun p q => SimplicialThickening.hom_ext _ _ p q fun t => by
    rw [Subsingleton.elim t i.as]; exact ⟨fun _ => q.left, fun _ => p.left⟩⟩

/-- The inclusions of paths of `ℭ[Δ⁰]` are subsingletons. -/
instance (i j : Thick0) (p q : i ⟶ j) : Subsingleton (p ⟶ q) :=
  InducedCategory.homEquiv.injective.subsingleton

/-- The hom-space `ℭ[Δ⁰](i, i)` is a point: its unit `eId` is an isomorphism. -/
instance isIso_eId (i : Thick0) : IsIso (eId SSet.{0} i) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  dsimp [eId, EnrichedCategory.id]
  refine ⟨fun a b _ => rfl, fun y => ⟨⟨⟩, ?_⟩⟩
  exact CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ => Subsingleton.elim _ _)

open CategoryTheory.SimplicialCategory CategoryTheory.SimplicialCategory.LeftModule

/-- Over `ℭ[Δ⁰]` the action is forced by `act_id`, so every family of components commutes with
the actions. -/
theorem comm_of_thick0 (X Y : LeftModule Thick0 SSet.{0}) (g : ∀ i, X.obj i ⟶ Y.obj i)
    (i j : Thick0) : X.act i j ≫ g j = g i ⊵ᵣ sHom i j ≫ Y.act i j := by
  obtain rfl := Subsingleton.elim i j
  rw [← cancel_epi (X.obj i ⊴ᵣ eId SSet i), reassoc_of% (X.act_id i), action_exchange_assoc,
    Y.act_id, actionUnitIso_hom_naturality]

/-- The map of `ℭ[Δ⁰]`-diagrams with components `g`. -/
def mkHom {X Y : LeftModule Thick0 SSet.{0}} (g : ∀ i, X.obj i ⟶ Y.obj i) : X ⟶ Y :=
  (⟨g, comm_of_thick0 X Y g⟩ : Hom X Y)

/-- The generator `A → [F_i A]_i` over `ℭ[Δ⁰]` is an isomorphism. -/
instance (A : SSet.{0}) : IsIso (freeUnit (default : Thick0) A) := by
  have := isIso_eId (default : Thick0)
  have h := MonoidalRightAction.isIso_actionHomRight A (eId SSet.{0} (default : Thick0))
  exact IsIso.comp_isIso' inferInstance h

/-- `[F_i A]_i ≅ A` over `ℭ[Δ⁰]`, inverse to the generator. -/
noncomputable def freeUnitIso (A : SSet.{0}) :
    ((free SSet.{0} (default : Thick0)).obj A).obj default ≅ A :=
  (asIso (freeUnit (default : Thick0) A)).symm

instance : (forget Thick0 SSet.{0}).Faithful where
  map_injective h := hom_ext fun i => congrArg (fun f => NatTrans.app f ⟨i⟩) h

instance : (forget Thick0 SSet.{0}).Full where
  map_surjective f := ⟨mkHom fun i => f.app ⟨i⟩, NatTrans.ext (funext fun ⟨_⟩ => rfl)⟩

instance : (forget Thick0 SSet.{0}).EssSurj where
  mem_essImage F := ⟨(free SSet.{0} (default : Thick0)).obj (F.obj ⟨default⟩),
    ⟨Discrete.natIso fun ⟨i⟩ => by
      obtain rfl := Subsingleton.elim i default
      exact freeUnitIso _⟩⟩

/-- Over `ℭ[Δ⁰]` the forgetful functor `U : M^I → M^ob(I)` is an equivalence. -/
instance : (forget Thick0 SSet.{0}).IsEquivalence where

/-- Evaluation at the object of `ℭ[Δ⁰]`. -/
abbrev evalThick0 : LeftModule Thick0 SSet.{0} ⥤ SSet.{0} :=
  forget Thick0 SSet.{0} ⋙ (evaluation (Discrete Thick0) SSet.{0}).obj ⟨default⟩

instance : evalThick0.Faithful where
  map_injective {X Y f g} h := hom_ext fun i => by
    obtain rfl := Subsingleton.elim i default
    exact h

instance : evalThick0.Full where
  map_surjective {X Y} f := ⟨mkHom fun i =>
    eqToHom (congrArg X.obj (Subsingleton.elim i default)) ≫ (f : X.obj default ⟶ Y.obj default) ≫
      eqToHom (congrArg Y.obj (Subsingleton.elim default i)),
    by
      change 𝟙 _ ≫ f ≫ 𝟙 _ = f
      rw [Category.id_comp, Category.comp_id]⟩

instance : evalThick0.EssSurj where
  mem_essImage A := ⟨(free SSet.{0} (default : Thick0)).obj A, ⟨freeUnitIso A⟩⟩

instance : evalThick0.IsEquivalence where

/-- The inclusion `ℭ[Δ⁰] → ℭ[Δ²]` of the vertex `0`. -/
def vertex0 : EnrichedFunctor SSet.{0} Thick0 Thick2 :=
  SimplicialThickening.functor ⟨fun _ => 0, monotone_const⟩

/-- Restriction along `vertex0` is a right adjoint: after the equivalence `evalThick0` it is
evaluation at `0`, right adjoint to the free diagram `F_0`. -/
instance : (restriction SSet.{0} vertex0).IsRightAdjoint := by
  have : (forget Thick2 SSet.{0} ⋙
      (evaluation (Discrete Thick2) SSet.{0}).obj ⟨vertex0.obj default⟩).IsRightAdjoint :=
    ⟨_, free_adjunction _⟩
  refine (Functor.isRightAdjoint_comp_iff_left _ evalThick0).1 ?_
  let e : forget Thick2 SSet.{0} ⋙
      (evaluation (Discrete Thick2) SSet.{0}).obj ⟨vertex0.obj default⟩ ≅
      restriction SSet.{0} vertex0 ⋙ evalThick0 :=
    NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  exact Functor.isRightAdjoint_of_iso e

section Comonad

variable {D : Type*} [Category D] (G : Comonad D) (X : D)

/-- For a comonad with invertible counit, `G ε_Y = ε_{GY}`. -/
theorem map_ε_eq [IsIso G.ε] (Y : D) : G.map (G.ε.app Y) = G.ε.app (G.obj Y) := by
  rw [← cancel_mono (G.ε.app Y)]
  exact G.ε.naturality (G.ε.app Y)

/-- For a comonad with invertible counit, every face of the bar construction is the counit. -/
theorem barFace_eq [IsIso G.ε] (n : ℕ) (k : Fin (n + 1)) :
    G.barFace X n k = G.ε.app (G.barObj X n) := by
  induction n with
  | zero =>
    obtain ⟨_ | _, h⟩ := k
    · rw [Comonad.barFace]
    · omega
  | succ n ih =>
    obtain ⟨_ | i, h⟩ := k
    · rw [Comonad.barFace]
    · rw [Comonad.barFace, ih ⟨i, by omega⟩]
      exact map_ε_eq G _

/-- For a comonad with invertible counit, every degeneracy of the bar construction is a section
of the counit. -/
theorem barDegeneracy_ε [IsIso G.ε] (n : ℕ) (k : Fin (n + 1)) :
    G.barDegeneracy X n k ≫ G.ε.app (G.barObj X (n + 1)) = 𝟙 _ := by
  induction n with
  | zero =>
    obtain ⟨_ | _, h⟩ := k
    · rw [Comonad.barDegeneracy]; exact G.left_counit _
    · omega
  | succ n ih =>
    obtain ⟨_ | j, h⟩ := k
    · rw [Comonad.barDegeneracy]; exact G.left_counit _
    · rw [Comonad.barDegeneracy]
      change _ ≫ G.ε.app (G.obj (G.barObj X (n + 1))) = _
      rw [← map_ε_eq]
      refine (G.map_comp _ _).symm.trans ?_
      rw [ih ⟨j, by omega⟩]
      exact G.map_id _

/-- The iterates `Gᵐ X ≅ X` through the invertible counit. -/
noncomputable def barObjIso [IsIso G.ε] (m : ℕ) : G.barObj X m ≅ X :=
  Nat.rec (motive := fun m => G.barObj X m ≅ X) (Iso.refl X)
    (fun m e => @asIso _ _ _ _ (G.ε.app (G.barObj X m)) (NatIso.isIso_app_of_isIso G.ε _) ≪≫ e) m

/-- Under `barObjIso`, the counit `Gᵐ⁺¹ X → Gᵐ X` is the identity of `X`. -/
theorem barObjIso_inv_ε_hom [IsIso G.ε] (m : ℕ) :
    (barObjIso G X (m + 1)).inv ≫ G.ε.app (G.barObj X m) ≫ (barObjIso G X m).hom = 𝟙 _ :=
  (barObjIso G X (m + 1)).inv_hom_id

/-- Under `barObjIso`, every degeneracy is the identity of `X`. -/
theorem barObjIso_inv_σ_hom [IsIso G.ε] (n : ℕ) (k : Fin (n + 1)) :
    (barObjIso G X (n + 1)).inv ≫ G.barDegeneracy X n k ≫ (barObjIso G X (n + 2)).hom =
      𝟙 _ := by
  have h : G.barDegeneracy X n k ≫ (barObjIso G X (n + 2)).hom = (barObjIso G X (n + 1)).hom := by
    change G.barDegeneracy X n k ≫ G.ε.app _ ≫ (barObjIso G X (n + 1)).hom = _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (barObjIso G X (n + 1)).hom) (barDegeneracy_ε G X n k)).trans
        (Category.id_comp _))
  rw [h, Iso.inv_hom_id]

end Comonad

instance : IsIso (freeComonad Thick0 SSet.{0}).ε :=
  inferInstanceAs (IsIso (Adjunction.ofIsRightAdjoint (forget Thick0 SSet.{0})).counit)

/-- The bar construction `B_•(ℭ[Δ²], ℭ[Δ⁰], X)` along the vertex `0 : ℭ[Δ⁰] → ℭ[Δ²]`: the
comonad `FU` on `ℭ[Δ⁰]`-diagrams has invertible counit, so `B_•` is the constant simplicial
`ℭ[Δ²]`-diagram at `L_α X ≅ F_0 X`, with `B_n ≅ L_α (FU)ⁿ⁺¹ X` through the counit. -/
noncomputable def barVertex0 (X : LeftModule Thick0 SSet.{0}) : BarConstruction vertex0 X where
  toSimplicial := (Functor.const _).obj ((leftInduction SSet.{0} vertex0).obj X)
  iso n := (leftInduction SSet.{0} vertex0).mapIso (barObjIso _ X (n + 1)).symm
  δ_eq n k := by
    rw [Functor.mapIso_hom, Functor.mapIso_inv, ← Functor.map_comp, ← Functor.map_comp,
      barFace_eq]
    exact ((congrArg (leftInduction SSet.{0} vertex0).map
      (barObjIso_inv_ε_hom _ X (n + 1))).trans (CategoryTheory.Functor.map_id _ _)).symm
  σ_eq n k := by
    rw [Functor.mapIso_hom, Functor.mapIso_inv, ← Functor.map_comp, ← Functor.map_comp]
    exact ((congrArg (leftInduction SSet.{0} vertex0).map
      (barObjIso_inv_σ_hom _ X n k)).trans (CategoryTheory.Functor.map_id _ _)).symm

/-- `B_•(ℭ[Δ²], ℭ[Δ⁰], F_0 Δ[1])` for the free `ℭ[Δ⁰]`-diagram on `Δ[1]`. -/
noncomputable def barDeltaOne :
    BarConstruction vertex0 ((free SSet.{0} (default : Thick0)).obj Δ[1]) :=
  barVertex0 _

end Bar

end HT.Witnesses.AlgebraicTopology.SimplicialCategory.Diagrams


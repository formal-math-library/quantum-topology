import Canon.AlgebraicTopology.SimplicialCategory.Diagrams
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.AlgebraicTopology.SimplicialNerve

universe v u u₂ v₂

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalRightAction

namespace CategoryTheory.SimplicialCategory.LeftModule

variable {I : Type u} [Category.{v} I] [SimplicialCategory I]
  {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction SSet.{v} M]

/-- The generator `A ≅ A ⊙ 𝟙 → A ⊙ I(i,i) = [F_i A]_i`, through `id_i`. -/
noncomputable abbrev freeUnit (i : I) (A : M) : A ⟶ ((free M i).obj A).obj i :=
  (ρᵣ A).inv ≫ A ⊴ᵣ eId SSet i

/-- The generator of `F_i A`, acted on by `I(i,j)`, gives the identity of `[F_i A]_j`: the action
of the free diagram is composition in `I`, with `id_i` as a unit. -/
theorem free_unit_act (i j : I) (A : M) :
    freeUnit i A ⊵ᵣ sHom i j ≫ ((free M i).obj A).act i j = 𝟙 _ := by
  have h : eId SSet i ▷ sHom i j ≫ sHomComp i i j = (λ_ (sHom i j)).hom := by
    simpa only [Iso.hom_inv_id_assoc, Category.comp_id] using (λ_ _).hom ≫= e_id_comp SSet i j
  have e1 : (A ⊴ᵣ eId SSet i) ⊵ᵣ sHom i j ≫ (αᵣ A (sHom i i) (sHom i j)).inv =
      (αᵣ A _ _).inv ≫ A ⊴ᵣ (eId SSet i ▷ sHom i j) := by
    simp only [actionHomRight_whiskerRight, Iso.inv_hom_id_assoc]
  dsimp only [free, freeUnit]
  rw [comp_actionHomLeft, Category.assoc, reassoc_of% e1, ← actionHomRight_comp, h,
    actionHom_leftUnitor, Iso.inv_hom_id_assoc, ← comp_actionHomLeft, Iso.inv_hom_id,
    id_actionHomLeft]

/-- The map `F_i A → X` extending `f : A → X_i`, `A ⊙ I(i,j) → X_i ⊙ I(i,j) → X_j`. -/
noncomputable def freeLift {i : I} {A : M} {X : LeftModule I M} (f : A ⟶ X.obj i) :
    Hom ((free M i).obj A) X where
  app j := f ⊵ᵣ sHom i j ≫ X.act i j
  comm j k := by
    dsimp only [free]
    simp only [Category.assoc]
    rw [action_exchange_assoc, X.act_comp, actionHomLeft_tensor_assoc]
    simp only [Iso.inv_hom_id_assoc, comp_actionHomLeft, Category.assoc]

/-- The lift `freeLift f` restricts along the generator to `f`. -/
lemma freeUnit_freeLift {i : I} {A : M} {X : LeftModule I M} (f : A ⟶ X.obj i) :
    freeUnit i A ≫ Hom.app (freeLift f) i = f := by
  show ((ρᵣ A).inv ≫ A ⊴ᵣ eId SSet i) ≫ f ⊵ᵣ sHom i i ≫ X.act i i = f
  rw [Category.assoc, action_exchange_assoc, X.act_id]
  simp only [unit_actionHomRight, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc]

/-- `F_i ⊣ ev_i`: every `f : A → X_i` extends uniquely to a map of diagrams `F_i A → X` whose
restriction along the generator is `f`. -/
theorem free_universal {i : I} {A : M} (X : LeftModule I M) (f : A ⟶ X.obj i) :
    ∃! g : (free M i).obj A ⟶ X, freeUnit i A ≫ Hom.app g i = f := by
  refine ⟨freeLift f, freeUnit_freeLift f, fun g hg => hom_ext fun j => ?_⟩
  have h2 := freeUnit i A ⊵ᵣ sHom i j ≫= Hom.comm g i j
  erw [reassoc_of% free_unit_act, Category.id_comp] at h2
  rw [h2, ← comp_actionHomLeft_assoc, show freeUnit i A ≫ Hom.app g i = f from hg]
  rfl

/-- `F_i ⊣ ev_i` as an adjunction, with `ev_i = forget I M ⋙ (evaluation (Discrete I) M).obj ⟨i⟩`:
maps `F_i A → X` correspond naturally to maps `A → X_i`. -/
theorem free_adjunction (i : I) :
    Nonempty (free M i ⊣ forget I M ⋙ (evaluation (Discrete I) M).obj ⟨i⟩) :=
  ⟨Adjunction.mkOfHomEquiv
    { homEquiv A X :=
        { toFun g := freeUnit i A ≫ Hom.app g i
          invFun f := freeLift f
          left_inv _ := (free_universal X _).unique (freeUnit_freeLift _) rfl
          right_inv f := freeUnit_freeLift f }
      homEquiv_naturality_left_symm f g := hom_ext fun j =>
        comp_actionHomLeft_assoc f g (sHom i j) _
      homEquiv_naturality_right _ _ := (Category.assoc _ _ _).symm }⟩

/-- For `I` with no objects, every hom-set `X ⟶ Y` of `I`-diagrams is a singleton. -/
theorem unique_hom_of_isEmpty [IsEmpty I] (X Y : LeftModule I M) : Nonempty (Unique (X ⟶ Y)) :=
  ⟨{ default := (⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩ : Hom X Y)
     uniq _ := hom_ext fun i => isEmptyElim i }⟩

variable {J : Type u} [Category.{v} J] [SimplicialCategory J]
  {K : Type u} [Category.{v} K] [SimplicialCategory K]

/-- Restriction is contravariantly functorial: `(β ∘ α)^* X` and `α^* (β^* X)` carry the same
action, `X_{βαi} ⊙ I(i,i') → X_{βαi} ⊙ K(βαi,βαi') → X_{βαi'}`. -/
theorem restriction_comp_act (α : EnrichedFunctor SSet.{v} I J) (β : EnrichedFunctor SSet.{v} J K)
    (X : LeftModule K M) (i i' : I) :
    ((restriction M (α.comp SSet β)).obj X).act i i' =
      ((restriction M α).obj ((restriction M β).obj X)).act i i' := by
  show X.obj _ ⊴ᵣ (α.map i i' ≫ β.map _ _) ≫ X.act _ _ =
    X.obj _ ⊴ᵣ α.map i i' ≫ X.obj _ ⊴ᵣ β.map _ _ ≫ X.act _ _
  rw [actionHomRight_comp_assoc]

/-- Restriction along the identity is isomorphic to the identity functor. -/
noncomputable def restrictionIdIso :
    𝟭 (LeftModule I M) ≅ restriction M (EnrichedFunctor.id SSet I) :=
  NatIso.ofComponents (fun X =>
    { hom := { app _ := 𝟙 _, comm i j := by
                show X.act i j ≫ 𝟙 _ = 𝟙 _ ⊵ᵣ sHom i j ≫ X.obj i ⊴ᵣ 𝟙 (sHom i j) ≫ X.act i j
                simp only [Category.comp_id, id_actionHomLeft, actionHomRight_id,
                  Category.id_comp] }
      inv := { app _ := 𝟙 _, comm i j := by
                show (X.obj i ⊴ᵣ 𝟙 (sHom i j) ≫ X.act i j) ≫ 𝟙 _ = 𝟙 _ ⊵ᵣ sHom i j ≫ X.act i j
                simp only [actionHomRight_id, Category.id_comp, Category.comp_id,
                  id_actionHomLeft] }
      hom_inv_id := hom_ext fun _ => Category.comp_id _
      inv_hom_id := hom_ext fun _ => Category.comp_id _ })
    (fun _ => hom_ext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Along the identity of `I`, `L_α X ≅ X`. -/
theorem leftInduction_id (X : LeftModule I M)
    [(restriction M (EnrichedFunctor.id SSet I)).IsRightAdjoint] :
    Nonempty ((leftInduction M (EnrichedFunctor.id SSet I)).obj X ≅ X) :=
  ⟨(Adjunction.leftAdjointUniq (Adjunction.ofIsRightAdjoint _)
    (Adjunction.id.ofNatIsoRight restrictionIdIso)).app X⟩

/-- Along the identity of `I`, `R_α X ≅ X`. -/
theorem rightInduction_id (X : LeftModule I M)
    [(restriction M (EnrichedFunctor.id SSet I)).IsLeftAdjoint] :
    Nonempty ((rightInduction M (EnrichedFunctor.id SSet I)).obj X ≅ X) :=
  ⟨(Adjunction.rightAdjointUniq (Adjunction.ofIsLeftAdjoint _)
    (Adjunction.id.ofNatIsoLeft restrictionIdIso)).app X⟩

/-- `L_α (F_i A) ≅ F_{αi} A`, naturally in `A`: `L_α` along a (not necessarily identity) map `α`
sends free diagrams to free diagrams. -/
theorem leftInduction_free (α : EnrichedFunctor SSet.{v} I J) [(restriction M α).IsRightAdjoint]
    (i : I) : Nonempty (free M i ⋙ leftInduction M α ≅ free M (α.obj i)) := by
  obtain ⟨a₁⟩ := free_adjunction (M := M) i
  obtain ⟨a₂⟩ := free_adjunction (M := M) (α.obj i)
  let e : restriction M α ⋙ forget I M ⋙ (evaluation (Discrete I) M).obj ⟨i⟩ ≅
      forget J M ⋙ (evaluation (Discrete J) M).obj ⟨α.obj i⟩ :=
    NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  exact ⟨((a₁.comp (Adjunction.ofIsRightAdjoint _)).ofNatIsoRight e).leftAdjointUniq a₂⟩

variable [(forget I M).IsRightAdjoint]

/-- The prescribed faces of the bar construction satisfy `d₀ d₀ = d₀ d₁ : (FU)² X → X`. -/
theorem barFace_simplicial (X : LeftModule I M) :
    (freeComonad I M).barFace X 1 0 ≫ (freeComonad I M).barFace X 0 0 =
      (freeComonad I M).barFace X 1 1 ≫ (freeComonad I M).barFace X 0 0 :=
  ((freeComonad I M).ε.naturality ((freeComonad I M).ε.app X)).symm

/-- The prescribed degeneracy `s₀` is a section of both faces: `d₀ s₀ = 1 = d₁ s₀` on `FU X`. -/
theorem barDegeneracy_face (X : LeftModule I M) :
    (freeComonad I M).barDegeneracy X 0 0 ≫ (freeComonad I M).barFace X 1 0 = 𝟙 _ ∧
      (freeComonad I M).barDegeneracy X 0 0 ≫ (freeComonad I M).barFace X 1 1 = 𝟙 _ :=
  ⟨(freeComonad I M).left_counit X, (freeComonad I M).right_counit X⟩

/-- `B_•(J, I, X)` exists when `I` is empty: every `I`-diagram is then isomorphic to `X` with all
endomorphisms trivial, so the constant simplicial object at `L_α X` satisfies `δ_eq` and `σ_eq`
at every level and index. -/
theorem barConstruction_nonempty_of_isEmpty [IsEmpty I] (α : EnrichedFunctor SSet.{v} I J)
    [(restriction M α).IsRightAdjoint] (X : LeftModule I M) :
    Nonempty (BarConstruction α X) := by
  let e (Y : LeftModule I M) : X ≅ Y :=
    { hom := ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩
      inv := ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩
      hom_inv_id := hom_ext fun i => isEmptyElim i
      inv_hom_id := hom_ext fun i => isEmptyElim i }
  have triv (f : X ⟶ X) : f = 𝟙 X := hom_ext fun i => isEmptyElim i
  let L := leftInduction M α
  refine ⟨{ toSimplicial := (Functor.const _).obj (L.obj X)
            iso n := L.mapIso (e _)
            δ_eq n k := ?_
            σ_eq n k := ?_ }⟩
  · rw [Functor.mapIso_hom, Functor.mapIso_inv, ← L.map_comp, ← L.map_comp, triv (_ ≫ _),
      L.map_id]
    rfl
  · rw [Functor.mapIso_hom, Functor.mapIso_inv, ← L.map_comp, ← L.map_comp, triv (_ ≫ _),
      L.map_id]
    rfl

/-- On `B_1 → B_0`, read through `b.iso`, the faces are `δ₀ = L_α ε_{FU X}` and
`δ₁ = L_α (FU ε_X)`, and the degeneracy `B_0 → B_1` is `σ₀ = L_α δ_X`, the comultiplication. -/
theorem barConstruction_δ_σ_zero {α : EnrichedFunctor SSet.{v} I J}
    [(restriction M α).IsRightAdjoint] {X : LeftModule I M} (b : BarConstruction α X) :
    b.toSimplicial.δ (n := 0) 0 = (b.iso 1).hom ≫
        (leftInduction M α).map ((freeComonad I M).ε.app ((freeComonad I M).obj X)) ≫
          (b.iso 0).inv ∧
      b.toSimplicial.δ (n := 0) 1 = (b.iso 1).hom ≫
        (leftInduction M α).map ((freeComonad I M).map ((freeComonad I M).ε.app X)) ≫
          (b.iso 0).inv ∧
      b.toSimplicial.σ (n := 0) 0 = (b.iso 0).hom ≫
        (leftInduction M α).map ((freeComonad I M).δ.app X) ≫ (b.iso 1).inv :=
  ⟨b.δ_eq 0 0, b.δ_eq 0 1, b.σ_eq 0 0⟩

end CategoryTheory.SimplicialCategory.LeftModule

namespace CategoryTheory.SimplicialCategory.LeftModule

/-- Mathlib's `SimplicialCategory C` is Dugger's simplicial category: hom simplicial sets
`sHom i j`, composition `sHomComp i j k : I(i,j) × I(j,k) → I(i,k)` (diagrammatic order) that is
associative and unital for the identities `id_i = eId SSet i : Δ[0] → I(i,i)`, and the morphisms
`i ⟶ j` are exactly the `0`-simplices of `I(i,j)`, with `𝟙 i` the `0`-simplex `id_i`.
Catalogue: ht-def-simplicial-category-2. -/
theorem simplicialCategory_agreement (C : Type u) [Category.{v} C] [SimplicialCategory C] :
    (∀ i j k l : C, (α_ _ _ _).inv ≫ sHomComp i j k ▷ sHom k l ≫ sHomComp i k l =
        sHom i j ◁ sHomComp j k l ≫ sHomComp i j l) ∧
      (∀ i j : C, (λ_ (sHom i j)).inv ≫ eId SSet i ▷ sHom i j ≫ sHomComp i i j = 𝟙 _) ∧
      (∀ i j : C, (ρ_ (sHom i j)).inv ≫ sHom i j ◁ eId SSet j ≫ sHomComp i j j = 𝟙 _) ∧
      (∀ i : C, homEquiv' i i (𝟙 i) = (sHom i i).unitHomEquiv (eId SSet i)) ∧
      ∀ i j : C, Function.Bijective (homEquiv' i j) := by
  refine ⟨e_assoc SSet, e_id_comp SSet, e_comp_id SSet, fun i => ?_,
    fun i j => (homEquiv' i j).bijective⟩
  show (sHom i i).unitHomEquiv (eHomEquiv SSet (𝟙 i)) = _
  rw [eHomEquiv_id]

end CategoryTheory.SimplicialCategory.LeftModule

namespace CategoryTheory.SimplicialCategory.LeftModule.PrepWitness

open Simplicial

/-- The simplicial thickening `ℭ[Δ²]` of `Fin 3`. -/
abbrev Thick2 := SimplicialThickening (Fin 3)

/-- The simplicial thickening `ℭ[Δ⁰]` of `Fin 1`, the terminal simplicial category. -/
abbrev Thick0 := SimplicialThickening (Fin 1)

/-- The edge `0 → 1` of `ℭ[Δ²]`, the path `{0, 1}`. -/
def edge01 : (⟨0⟩ : Thick2) ⟶ ⟨1⟩ where
  I := {0, 1}
  left_le k hk := by rcases hk with rfl | rfl <;> simp
  le_right k hk := by rcases hk with rfl | rfl <;> simp

/-- `ℭ[Δ⁰]` has a single object. -/
instance uniqueThick0 : Unique Thick0 where
  default := ⟨0⟩
  uniq a := congrArg SimplicialThickening.mk (Subsingleton.elim a.as 0)

/-- The hom-categories of `ℭ[Δ⁰]` are subsingletons. -/
instance subsingletonHomThick0 (i j : Thick0) : Subsingleton (i ⟶ j) :=
  ⟨fun p q => SimplicialThickening.hom_ext _ _ p q fun t => by
    rw [Subsingleton.elim t i.as]; exact ⟨fun _ => q.left, fun _ => p.left⟩⟩

/-- The inclusions of paths of `ℭ[Δ⁰]` are subsingletons. -/
instance subsingletonHomHomThick0 (i j : Thick0) (p q : i ⟶ j) : Subsingleton (p ⟶ q) :=
  InducedCategory.homEquiv.injective.subsingleton

/-- The hom-space `ℭ[Δ⁰](i, i)` is a point: its unit `eId` is an isomorphism. -/
instance isIso_eId_thick0 (i : Thick0) : IsIso (eId SSet.{0} i) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  dsimp [eId, EnrichedCategory.id]
  refine ⟨fun a b _ => rfl, fun y => ⟨⟨⟩, ?_⟩⟩
  exact CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ => Subsingleton.elim _ _)

/-- The inclusion `ℭ[Δ⁰] → ℭ[Δ²]` of the vertex `0`. -/
def vertex0 : EnrichedFunctor SSet.{0} Thick0 Thick2 :=
  SimplicialThickening.functor ⟨fun _ => 0, monotone_const⟩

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

/-- Over `ℭ[Δ⁰]` the action is forced by `act_id`, so every family of components commutes with
the actions. -/
theorem comm_of_thick0 (X Y : LeftModule Thick0 SSet.{0}) (g : ∀ i, X.obj i ⟶ Y.obj i)
    (i j : Thick0) : X.act i j ≫ g j = g i ⊵ᵣ sHom i j ≫ Y.act i j := by
  obtain rfl := Subsingleton.elim i j
  rw [← cancel_epi (X.obj i ⊴ᵣ eId SSet i), reassoc_of% (X.act_id i), action_exchange_assoc,
    Y.act_id, actionUnitIso_hom_naturality]

/-- The map of `ℭ[Δ⁰]`-diagrams with components `g`. -/
def mkHom {X Y : LeftModule Thick0 SSet.{0}} (g : ∀ i, X.obj i ⟶ Y.obj i) : X ⟶ Y :=
  (⟨g, comm_of_thick0 X Y g⟩ : LeftModule.Hom X Y)

/-- The generator `A → [F_i A]_i` over `ℭ[Δ⁰]` is an isomorphism. -/
instance isIso_freeUnit_thick0 (A : SSet.{0}) : IsIso (freeUnit (default : Thick0) A) := by
  have := isIso_eId_thick0 (default : Thick0)
  have h := MonoidalRightAction.isIso_actionHomRight A (eId SSet.{0} (default : Thick0))
  exact IsIso.comp_isIso' inferInstance h

/-- `[F_i A]_i ≅ A` over `ℭ[Δ⁰]`, inverse to the generator. -/
noncomputable def freeUnitIso (A : SSet.{0}) :
    ((free SSet.{0} (default : Thick0)).obj A).obj default ≅ A :=
  (asIso (freeUnit (default : Thick0) A)).symm

/-- The forgetful functor of `ℭ[Δ⁰]`-diagrams is faithful. -/
instance faithful_forget_thick0 : (forget Thick0 SSet.{0}).Faithful where
  map_injective h := hom_ext fun i => congrArg (fun f => NatTrans.app f ⟨i⟩) h

/-- The forgetful functor of `ℭ[Δ⁰]`-diagrams is full. -/
instance full_forget_thick0 : (forget Thick0 SSet.{0}).Full where
  map_surjective f := ⟨mkHom fun i => f.app ⟨i⟩, NatTrans.ext (funext fun ⟨_⟩ => rfl)⟩

/-- The forgetful functor of `ℭ[Δ⁰]`-diagrams is essentially surjective. -/
instance essSurj_forget_thick0 : (forget Thick0 SSet.{0}).EssSurj where
  mem_essImage F := ⟨(free SSet.{0} (default : Thick0)).obj (F.obj ⟨default⟩),
    ⟨Discrete.natIso fun ⟨i⟩ => by
      obtain rfl := Subsingleton.elim i default
      exact freeUnitIso _⟩⟩

/-- Over `ℭ[Δ⁰]` the forgetful functor `U : M^I → M^ob(I)` is an equivalence. -/
instance isEquivalence_forget_thick0 : (forget Thick0 SSet.{0}).IsEquivalence where

/-- Evaluation at the object of `ℭ[Δ⁰]`. -/
abbrev evalThick0 : LeftModule Thick0 SSet.{0} ⥤ SSet.{0} :=
  forget Thick0 SSet.{0} ⋙ (evaluation (Discrete Thick0) SSet.{0}).obj ⟨default⟩

/-- Evaluation at the object of `ℭ[Δ⁰]` is faithful. -/
instance faithful_evalThick0 : evalThick0.Faithful where
  map_injective {X Y f g} h := hom_ext fun i => by
    obtain rfl := Subsingleton.elim i default
    exact h

/-- Evaluation at the object of `ℭ[Δ⁰]` is full. -/
instance full_evalThick0 : evalThick0.Full where
  map_surjective {X Y} f := ⟨mkHom fun i =>
    eqToHom (congrArg X.obj (Subsingleton.elim i default)) ≫ (f : X.obj default ⟶ Y.obj default) ≫
      eqToHom (congrArg Y.obj (Subsingleton.elim default i)),
    by
      change 𝟙 _ ≫ f ≫ 𝟙 _ = f
      rw [Category.id_comp, Category.comp_id]⟩

/-- Evaluation at the object of `ℭ[Δ⁰]` is essentially surjective. -/
instance essSurj_evalThick0 : evalThick0.EssSurj where
  mem_essImage A := ⟨(free SSet.{0} (default : Thick0)).obj A, ⟨freeUnitIso A⟩⟩

/-- Evaluation at the object of `ℭ[Δ⁰]` is an equivalence. -/
instance isEquivalence_evalThick0 : evalThick0.IsEquivalence where

/-- Restriction along `vertex0` is a right adjoint: after the equivalence `evalThick0` it is
evaluation at `0`, right adjoint to the free diagram `F_0`. -/
instance isRightAdjoint_restriction_vertex0 : (restriction SSet.{0} vertex0).IsRightAdjoint := by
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

/-- The counit of the comonad `FU` on `ℭ[Δ⁰]`-diagrams is invertible. -/
instance isIso_freeComonad_ε_thick0 : IsIso (freeComonad Thick0 SSet.{0}).ε :=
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

end CategoryTheory.SimplicialCategory.LeftModule.PrepWitness

namespace CategoryTheory.SimplicialCategory

open Simplicial LeftModule LeftModule.PrepWitness

/-- The free `ℭ[Δ²]`-diagram `F_0 Δ[1]` in `SSet`, `j ↦ Δ[1] × ℭ[Δ²](0, j)`, acted on by
composition in `ℭ[Δ²]`.
Catalogue: ht-con-free-diagram-at-an-object. -/
noncomputable def freeDiagram_prepWitness : LeftModule Thick2 SSet.{0} :=
  (free SSet.{0} (⟨0⟩ : Thick2)).obj Δ[1]

/-- Precomposition with the edge `0 → 1`: the map of free `ℭ[Δ²]`-diagrams `F_1 𝟙 → F_0 𝟙`
corresponding to the vertex `{0, 1}` of `[F_0 𝟙]_1 = 𝟙 × ℭ[Δ²](0, 1)`.
Catalogue: ht-con-free-diagram-at-an-object. -/
noncomputable def precompEdge_prepWitness :
    LeftModule.Hom ((free SSet.{0} (⟨1⟩ : Thick2)).obj (𝟙_ SSet))
      ((free SSet.{0} (⟨0⟩ : Thick2)).obj (𝟙_ SSet)) :=
  freeLift (X := (free SSet.{0} (⟨0⟩ : Thick2)).obj (𝟙_ SSet))
    (eHomEquiv SSet edge01 ≫ (λ_ _).inv)

/-- `B_•(ℭ[Δ²], ℭ[Δ⁰], F_0 Δ[1])` for the free `ℭ[Δ⁰]`-diagram on `Δ[1]`: the simplicial
`ℭ[Δ²]`-diagram with `B_n ≅ L_α (FU)ⁿ⁺¹ (F_0 Δ[1])`, `L_α` the free extension along `0`.
Catalogue: ht-con-two-sided-bar-construction-2. -/
noncomputable def barDelta1_prepWitness :
    BarConstruction vertex0 ((free SSet.{0} (default : Thick0)).obj Δ[1]) :=
  barVertex0 _

end CategoryTheory.SimplicialCategory


import Canon.AlgebraicTopology.Spectrum.Thom.RModule
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
import Canon.AlgebraicTopology.Spectrum.Thom.Trivialization.Sanity

universe u v w

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial

noncomputable section

namespace SSet.ThomRModuleSanity

/-- A simplicial operator `[0] ⟶ [0]` acts as the identity on vertices. -/
theorem map_zero_self (C : SSet.{w}) (f : Opposite.op ⦋0⦌ ⟶ Opposite.op ⦋0⦌) (x : C _⦋0⦌) :
    C.map f x = x := by
  rw [show f = 𝟙 _ from Quiver.Hom.unop_inj (Subsingleton.elim _ _), Functor.map_id_apply]

/-- A constant map takes every vertex to its value. -/
theorem const_app_zero {X Y : SSet.{w}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app _ x = y :=
  map_zero_self Y _ y

/-- A map between terminal simplicial sets is an isomorphism. -/
theorem isIso_of_isTerminal {X Y : SSet.{w}} (hX : IsTerminal X) (hY : IsTerminal Y)
    (f : X ⟶ Y) : IsIso f :=
  ⟨⟨hX.from _, hX.hom_ext _ _, hY.hom_ext _ _⟩⟩

/-- A product of terminal simplicial sets is terminal. -/
def isTerminalTensor {A B : SSet.{w}} (hA : IsTerminal A) (hB : IsTerminal B) :
    IsTerminal (A ⊗ B) :=
  IsTerminal.ofUniqueHom (fun W => lift (hA.from W) (hB.from W))
    (fun _ _ => CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext _ _) (hB.hom_ext _ _))

/-- A simplicial set with no vertices is initial. -/
def isInitialOfIsEmpty (K : SSet.{w}) [IsEmpty (K _⦋0⦌)] : IsInitial K :=
  have (n : SimplexCategoryᵒᵖ) : IsEmpty (K.obj n) :=
    ⟨fun σ => isEmptyElim (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op σ)⟩
  IsInitial.ofUniqueHom
    (fun _ => { app := fun _ => ↾fun σ => isEmptyElim σ
                naturality := fun _ _ _ => by ext σ; exact isEmptyElim σ })
    (fun _ _ => by ext n σ; exact isEmptyElim σ)

/-- A cocone on a diagram indexed by an initial simplicial set is just its apex. -/
theorem isIso_coconeSpace_snd_of_isInitial {K S : SSet.{w}} (hK : IsInitial K) (p : K ⟶ S) :
    IsIso (pullback.snd _ _ : coconeSpace p ⟶ S) := by
  have hT (Y : SSet.{w}) : IsTerminal ((ihom K).obj Y) :=
    IsTerminal.ofIso isTerminalTensorUnit (powZero (C := SSet.{w}) (B := Y) hK).symm
  have : IsIso (lift ((ihom K).map (S.evVertex 0)) ((ihom K).map (S.evVertex 1))) :=
    isIso_of_isTerminal (hT _) (isTerminalTensor (hT _) (hT _)) _
  infer_instance

/-- A map `f : X ⟶ Y` induces `homSpace X a b ⟶ homSpace Y (f a) (f b)`. -/
def homSpaceMap {X Y : SSet.{w}} (f : X ⟶ Y) (a b : X _⦋0⦌) :
    homSpace X a b ⟶ homSpace Y (f.app _ a) (f.app _ b) :=
  pullback.map _ _ _ _ ((ihom Δ[1]).map f) (𝟙 Δ[0]) (f ⊗ₘ f)
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, ← ihom.ev_naturality, lift_whiskerLeft_assoc,
          comp_lift_assoc, comp_const, Category.comp_id, Category.id_comp, Functor.id_obj])
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd,
          lift_fst_assoc, lift_snd_assoc, const_comp, Category.id_comp])

instance {X Y : SSet.{w}} (f : X ⟶ Y) [IsIso f] (a b : X _⦋0⦌) : IsIso (homSpaceMap f a b) := by
  unfold homSpaceMap
  have : IsIso (f ⊗ₘ f) := inferInstance
  have : IsIso (𝟙 (Δ[0] : SSet.{w})) := inferInstance
  have : IsIso ((ihom Δ[1]).map f) := inferInstance
  apply pullback.map_isIso

/-- An isomorphism `X ≅ Y` induces isomorphisms of mapping spaces. -/
def homSpaceIso {X Y : SSet.{w}} (e : X ≅ Y) (a b : X _⦋0⦌) :
    homSpace X a b ≅ homSpace Y (e.hom.app _ a) (e.hom.app _ b) :=
  asIso (homSpaceMap e.hom a b)

/-- Contractibility (`toUnit` a trivial fibration) is invariant under isomorphism. -/
theorem trivialFibrations_toUnit_of_iso {H H' : SSet.{w}} (e : H ≅ H')
    (h : trivialFibrations (toUnit H)) : trivialFibrations (toUnit H') := by
  rw [show toUnit H' = e.inv ≫ toUnit H from Subsingleton.elim _ _]
  exact (MorphismProperty.monomorphisms _).rlp.comp_mem _ _ (MorphismProperty.rlp_of_isIso _ _) h

/-- Initial vertices are invariant under isomorphism. -/
theorem isHomInitial_of_iso {P Q : SSet.{w}} (e : P ≅ Q) {v : P _⦋0⦌}
    (h : IsHomInitial P v) : IsHomInitial Q (e.hom.app _ v) := by
  intro w
  obtain ⟨w, rfl⟩ : ∃ w', e.hom.app _ w' = w :=
    ⟨e.inv.app _ w, by simp only [Iso.inv_hom_id_app_apply]⟩
  exact trivialFibrations_toUnit_of_iso (homSpaceIso e v w) (h w)

/-- The source of the path `Δ¹ ⟶ C` underlying a point of `Map(a, b)`. -/
def pathSource {C : SSet.{w}} {a b : C _⦋0⦌} (v : (homSpace C a b) _⦋0⦌) : C _⦋0⦌ :=
  (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C).app _
    ((pullback.fst _ _ : homSpace C a b ⟶ (ihom Δ[1]).obj C).app _ v)

/-- The target of the path `Δ¹ ⟶ C` underlying a point of `Map(a, b)`. -/
def pathTarget {C : SSet.{w}} {a b : C _⦋0⦌} (v : (homSpace C a b) _⦋0⦌) : C _⦋0⦌ :=
  (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C).app _
    ((pullback.fst _ _ : homSpace C a b ⟶ (ihom Δ[1]).obj C).app _ v)

/-- The condition of the pullback defining `Map(a, b)`, on its two components. -/
theorem homSpace_condition (C : SSet.{w}) (a b : C _⦋0⦌) :
    (pullback.fst _ _ : homSpace C a b ⟶ _) ≫
        lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C = const a ∧
      (pullback.fst _ _ : homSpace C a b ⟶ _) ≫
        lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C = const b := by
  have h := pullback.condition
    (f := lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C)
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C))
    (g := lift (const (X := Δ[0]) a) (const b))
  exact ⟨by simpa only [Category.assoc, lift_fst, comp_const] using h =≫ fst _ _,
    by simpa only [Category.assoc, lift_snd, comp_const] using h =≫ snd _ _⟩

/-- A point of `Map(a, b)` is a path from `a`. -/
theorem pathSource_eq {C : SSet.{w}} {a b : C _⦋0⦌} (v : (homSpace C a b) _⦋0⦌) :
    pathSource v = a :=
  (congrArg (fun φ => φ.app _ v) (homSpace_condition C a b).1).trans (const_app_zero a v)

/-- A point of `Map(a, b)` is a path to `b`. -/
theorem pathTarget_eq {C : SSet.{w}} {a b : C _⦋0⦌} (v : (homSpace C a b) _⦋0⦌) :
    pathTarget v = b :=
  (congrArg (fun φ => φ.app _ v) (homSpace_condition C a b).2).trans (const_app_zero b v)

variable {C : Type u} [Category.{v} C]

/-- A vertex of a simplex of a nerve is the object at that index. -/
theorem nerve_vertex_obj {n : ℕ} (σ : (nerve C) _⦋n⦌) (i : Fin (n + 1)) :
    ((nerve C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ).obj 0 = σ.obj i :=
  rfl

/-- Maps into the nerve of a category with subsingleton hom-sets agree if they agree on
vertices. -/
theorem nerve_hom_ext [∀ a b : C, Subsingleton (a ⟶ b)] {Z : SSet} {f g : Z ⟶ nerve C}
    (h : ∀ z : Z _⦋0⦌, f.app _ z = g.app _ z) : f = g := by
  ext ⟨⟨n⟩⟩ : 3
  funext σ
  refine ComposableArrows.ext (F := f.app _ σ) (G := g.app _ σ) (fun i => ?_)
    (fun _ _ => Subsingleton.elim _ _)
  have e := congrArg (fun τ : ComposableArrows C 0 => τ.obj 0)
    (h (Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ))
  simp only [NatTrans.naturality_apply] at e
  exact e

/-- Evaluating a curried map `Δ¹ ⊗ Y ⟶ Z` at a vertex `i` of `Δ¹`. -/
theorem curry_evAt {Y Z : SSet.{w}} (h : Δ[1] ⊗ Y ⟶ Z) (i : Δ[1] _⦋0⦌) :
    curry h ≫ lift (const i) (𝟙 _) ≫ (ihom.ev Δ[1]).app Z = lift (const i) (𝟙 _) ≫ h := by
  rw [← Category.assoc, comp_lift, comp_const, Category.comp_id,
    show lift (const i) (curry h) = lift (const i) (𝟙 Y) ≫ (Δ[1] ◁ curry h) by
      rw [lift_whiskerLeft, Category.id_comp], Category.assoc, ← uncurry_eq, uncurry_curry]

/-- A map `Δ¹ ⊗ Y ⟶ Z` at a vertex `(i, y)` is its curry evaluated at `i`, at `y`. -/
theorem uncurry_app_zero {Y Z : SSet.{w}} (u : Y ⟶ (ihom Δ[1]).obj Z) (i : Δ[1] _⦋0⦌)
    (y : Y _⦋0⦌) :
    (uncurry u).app _ ((i, y) : (Δ[1] ⊗ Y) _⦋0⦌) =
      (u ≫ lift (const i) (𝟙 _) ≫ (ihom.ev Δ[1]).app Z).app _ y := by
  rw [← curry_uncurry u, curry_evAt, uncurry_curry]
  change _ = (uncurry u).app _ ((const i).app _ y, y)
  rw [const_app_zero]

/-- The edge `Δ¹ ⟶ N(C)` of a morphism `φ : a ⟶ b`. -/
abbrev nerveEdge {a b : C} (φ : a ⟶ b) : Δ[1] ⟶ nerve C :=
  yonedaEquiv.symm (ComposableArrows.mk₁ φ)

theorem nerveEdge_zero {a b : C} (φ : a ⟶ b) :
    (nerveEdge φ).app _ (stdSimplex.obj₀Equiv.symm 0) = ComposableArrows.mk₀ a :=
  ComposableArrows.ext₀ rfl

theorem nerveEdge_one {a b : C} (φ : a ⟶ b) :
    (nerveEdge φ).app _ (stdSimplex.obj₀Equiv.symm 1) = ComposableArrows.mk₀ b :=
  ComposableArrows.ext₀ rfl

/-- In the nerve of a category in which every hom-set is a singleton, every mapping space
is contractible, so every vertex is initial. -/
theorem isHomInitial_nerve [∀ a b : C, Subsingleton (a ⟶ b)] (hom : ∀ a b : C, a ⟶ b)
    (a : (nerve C) _⦋0⦌) : IsHomInitial (nerve C) a := by
  intro b
  obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective a
  obtain ⟨y, rfl⟩ := ComposableArrows.mk₀_surjective b
  let v : Δ[0] ⟶ homSpace (nerve C) (ComposableArrows.mk₀ x) (ComposableArrows.mk₀ y) :=
    pullback.lift (curry (fst _ _ ≫ nerveEdge (hom x y))) (𝟙 _) (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, curry_evAt, lift_fst_assoc, const_comp,
          nerveEdge_zero, Category.id_comp]
      · simp only [Category.assoc, lift_snd, curry_evAt, lift_fst_assoc, const_comp,
          nerveEdge_one, Category.id_comp])
  have hH : IsTerminal (homSpace (nerve C) (ComposableArrows.mk₀ x) (ComposableArrows.mk₀ y)) :=
    IsTerminal.ofUniqueHom (fun Y => stdSimplex.isTerminalObj₀.from Y ≫ v) fun Y p => by
      refine pullback.hom_ext (uncurry_injective (nerve_hom_ext fun z => ?_))
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
      obtain ⟨i, w⟩ := z
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
      have h0 (q : Y ⟶ homSpace (nerve C) (ComposableArrows.mk₀ x) (ComposableArrows.mk₀ y)) :
          (q ≫ pullback.fst _ _) ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
            (ihom.ev Δ[1]).app (nerve C) = const (ComposableArrows.mk₀ x) := by
        exact (Category.assoc _ _ _).trans
          ((congrArg (q ≫ ·) (homSpace_condition _ _ _).1).trans (comp_const _ _))
      have h1 (q : Y ⟶ homSpace (nerve C) (ComposableArrows.mk₀ x) (ComposableArrows.mk₀ y)) :
          (q ≫ pullback.fst _ _) ≫ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
            (ihom.ev Δ[1]).app (nerve C) = const (ComposableArrows.mk₀ y) := by
        exact (Category.assoc _ _ _).trans
          ((congrArg (q ≫ ·) (homSpace_condition _ _ _).2).trans (comp_const _ _))
      rw [uncurry_app_zero, uncurry_app_zero]
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
      · exact congrArg (fun φ => φ.app _ w) ((h0 p).trans (h0 _).symm)
      · exact congrArg (fun φ => φ.app _ w) ((h1 p).trans (h1 _).symm)
  have := isIso_of_isTerminal hH isTerminalTensorUnit (toUnit _)
  exact MorphismProperty.rlp_of_isIso _ _

/-- Restriction of cocones keeps the apex: along `φ : K' ⟶ K` only the legs change.
Catalogue: ht-def-algebraic-rigid-thom-spectrum-of-a-map-to-bgl1r. -/
theorem coconeApex_coconeRestrict {K' K S : SSet.{w}} (φ : K' ⟶ K) {p : K ⟶ S} {q : K' ⟶ S}
    (h : φ ≫ p = q) (c : (coconeSpace p) _⦋0⦌) :
    coconeApex ((coconeRestrict φ h).app _ c) = coconeApex c := by
  change (coconeRestrict φ h ≫ (pullback.snd _ _ : coconeSpace q ⟶ S)).app _ c =
    (pullback.snd _ _ : coconeSpace p ⟶ S).app _ c
  rw [coconeRestrict, pullback.lift_snd, Category.comp_id]

/-- Functoriality of restriction, identities: restricting along `𝟙 K` is the identity of the
cocone quasi-category.
Catalogue: ht-def-algebraic-rigid-thom-spectrum-of-a-map-to-bgl1r. -/
theorem coconeRestrict_id {K S : SSet.{w}} (p : K ⟶ S) :
    coconeRestrict (𝟙 K) (Category.id_comp p) = 𝟙 (coconeSpace p) := by
  apply pullback.hom_ext
  · rw [coconeRestrict, pullback.lift_fst, pre_id, NatTrans.id_app, Category.comp_id,
      Category.id_comp]
  · rw [coconeRestrict, pullback.lift_snd, Category.comp_id, Category.id_comp]

/-- Functoriality of restriction, composites: restricting along `ψ ≫ φ` is restricting along `φ`,
then along `ψ` (the action of the Thom spectrum on maps over `R`-line is contravariant in cocones,
as precomposition).
Catalogue: ht-def-algebraic-rigid-thom-spectrum-of-a-map-to-bgl1r. -/
theorem coconeRestrict_comp {K'' K' K S : SSet.{w}} (ψ : K'' ⟶ K') (φ : K' ⟶ K) {p : K ⟶ S}
    {q : K' ⟶ S} {r : K'' ⟶ S} (h₁ : φ ≫ p = q) (h₂ : ψ ≫ q = r) :
    coconeRestrict (ψ ≫ φ) (by rw [Category.assoc, h₁, h₂]) =
      coconeRestrict φ h₁ ≫ coconeRestrict ψ h₂ := by
  apply pullback.hom_ext
  · simp only [coconeRestrict, pullback.lift_fst, pullback.lift_fst_assoc, pre_map,
      NatTrans.comp_app, Category.assoc]
  · simp only [coconeRestrict, Category.assoc, pullback.lift_snd, Category.comp_id]

/-- `Y` is *codiscrete*: a map into `Y` is determined by, and exists for, any choice of
its values on vertices (vertices read as maps out of `Δ⁰`). -/
def Codiscrete (Y : SSet.{w}) : Prop :=
  ∀ (Z : SSet.{w}) (φ : (Δ[0] ⟶ Z) → (Δ[0] ⟶ Y)),
    (∃ f : Z ⟶ Y, ∀ v, v ≫ f = φ v) ∧ ∀ f g : Z ⟶ Y, (∀ v : Δ[0] ⟶ Z, v ≫ f = v ≫ g) → f = g

/-- Maps into a codiscrete simplicial set agreeing on vertices are equal. -/
theorem Codiscrete.ext {Y : SSet.{w}} (hY : Codiscrete Y) {Z : SSet.{w}} (f g : Z ⟶ Y)
    (h : ∀ v : Δ[0] ⟶ Z, v ≫ f = v ≫ g) : f = g :=
  (hY Z fun v => v ≫ f).2 f g h

/-- `Δ⁰` is codiscrete. -/
theorem codiscrete_stdSimplex_zero : Codiscrete (Δ[0] : SSet.{w}) := fun Z _ =>
  ⟨⟨stdSimplex.isTerminalObj₀.from Z, fun _ => stdSimplex.isTerminalObj₀.hom_ext _ _⟩,
    fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- A product of codiscrete simplicial sets is codiscrete. -/
theorem Codiscrete.tensor {A B : SSet.{w}} (hA : Codiscrete A) (hB : Codiscrete B) :
    Codiscrete (A ⊗ B) := fun Z φ => by
  obtain ⟨⟨a, ha⟩, -⟩ := hA Z fun v => φ v ≫ fst _ _
  obtain ⟨⟨b, hb⟩, -⟩ := hB Z fun v => φ v ≫ snd _ _
  refine ⟨⟨lift a b, fun v => ?_⟩, fun f g h => ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, ha]
    · simp only [Category.assoc, lift_snd, hb]
  · refine CartesianMonoidalCategory.hom_ext _ _ (hA.ext _ _ fun v => ?_) (hB.ext _ _ fun v => ?_)
    · simp only [← Category.assoc, h]
    · simp only [← Category.assoc, h]

/-- A pullback of codiscrete simplicial sets is codiscrete. -/
theorem Codiscrete.pullback {A B C : SSet.{w}} {f : A ⟶ C} {g : B ⟶ C} (hA : Codiscrete A)
    (hB : Codiscrete B) (hC : Codiscrete C) : Codiscrete (pullback f g) := fun Z φ => by
  obtain ⟨⟨a, ha⟩, -⟩ := hA Z fun v => φ v ≫ pullback.fst _ _
  obtain ⟨⟨b, hb⟩, -⟩ := hB Z fun v => φ v ≫ pullback.snd _ _
  have hab : a ≫ f = b ≫ g := hC.ext _ _ fun v => by
    rw [← Category.assoc, ha, ← Category.assoc, hb, Category.assoc, Category.assoc,
      pullback.condition]
  refine ⟨⟨pullback.lift a b hab, fun v => ?_⟩, fun u u' h => ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst, ha]
    · simp only [Category.assoc, pullback.lift_snd, hb]
  · refine pullback.hom_ext (hA.ext _ _ fun v => ?_) (hB.ext _ _ fun v => ?_)
    · simp only [← Category.assoc, h]
    · simp only [← Category.assoc, h]

/-- The internal hom `Y^A` into a codiscrete `Y` is codiscrete. -/
theorem Codiscrete.exp {Y : SSet.{w}} (hY : Codiscrete Y) (A : SSet.{w}) :
    Codiscrete ((ihom A).obj Y) := fun Z φ => by
  obtain ⟨⟨F, hF⟩, -⟩ := hY (A ⊗ Z) fun w => lift (w ≫ fst _ _) (φ (w ≫ snd _ _)) ≫
    (ihom.ev A).app Y
  refine ⟨⟨curry F, fun v => ?_⟩, fun f g h => ?_⟩
  · rw [← curry_natural_left, ← curry_uncurry (φ v)]
    congr 1
    refine hY.ext _ _ fun w => ?_
    have hb : w ≫ snd A Δ[0] = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← Category.assoc, hF, uncurry_eq, ← lift_comp_fst_snd w, hb, lift_whiskerLeft_assoc]
    simp only [Category.assoc, whiskerLeft_fst, whiskerLeft_snd, lift_fst, lift_snd_assoc,
      Category.id_comp]
  · refine uncurry_injective (hY.ext _ _ fun w => ?_)
    rw [uncurry_eq, uncurry_eq, ← lift_comp_fst_snd w, lift_whiskerLeft_assoc,
      lift_whiskerLeft_assoc]
    rw [h (w ≫ snd _ _)]

/-- A vertex `v : Δ⁰ ⟶ Z` is `const` at its value. -/
theorem eq_const_yonedaEquiv {Z : SSet.{w}} (v : Δ[0] ⟶ Z) : v = const (yonedaEquiv v) := by
  rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

/-- A codiscrete simplicial set with a vertex is contractible. -/
theorem Codiscrete.trivialFibrations {Y : SSet.{w}} (hY : Codiscrete Y) (pt : Δ[0] ⟶ Y) :
    trivialFibrations (toUnit Y) := by
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {f g} sq => ?_⟩
  classical
  obtain ⟨⟨l, hl⟩, -⟩ := hY B fun b =>
    if h : ∃ a : Δ[0] ⟶ A, a ≫ i = b then h.choose ≫ f else pt
  refine ⟨⟨⟨l, hY.ext _ _ fun a => ?_, toUnit_unique _ _⟩⟩⟩
  have h : ∃ a' : Δ[0] ⟶ A, a' ≫ i = a ≫ i := ⟨a, rfl⟩
  rw [← Category.assoc, hl, dif_pos h, (cancel_mono i).1 h.choose_spec]

/-- In a codiscrete simplicial set every mapping space is contractible, so every vertex
is initial. -/
theorem Codiscrete.isHomInitial {Y : SSet.{w}} (hY : Codiscrete Y) (a : Y _⦋0⦌) :
    IsHomInitial Y a := by
  intro b
  classical
  obtain ⟨⟨q, hq⟩, -⟩ := hY Δ[1] fun e =>
    if e = const (stdSimplex.obj₀Equiv.symm 0) then const a else const b
  have h01 : (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{w}) ⟶ Δ[1]) ≠
      const (stdSimplex.obj₀Equiv.symm 0) := fun h => by
    have := congrArg yonedaEquiv h
    simp only [yonedaEquiv_const, EmbeddingLike.apply_eq_iff_eq] at this
    exact absurd this (by decide)
  have q0 := hq (const (stdSimplex.obj₀Equiv.symm 0))
  have q1 := hq (const (stdSimplex.obj₀Equiv.symm 1))
  rw [if_pos rfl] at q0
  rw [if_neg h01] at q1
  let v : Δ[0] ⟶ homSpace Y a b :=
    pullback.lift (curry (fst _ _ ≫ q)) (𝟙 _) (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, curry_evAt, lift_fst_assoc, q0, Category.id_comp]
      · simp only [Category.assoc, lift_snd, curry_evAt, lift_fst_assoc, q1, Category.id_comp])
  refine (hY.exp Δ[1]).pullback codiscrete_stdSimplex_zero
    (hY.tensor hY) |>.trivialFibrations v

/-- The nerve of a category in which every hom-set is a singleton is codiscrete: a map
into it is any choice of objects at the vertices. -/
theorem codiscrete_nerve [∀ a b : C, Subsingleton (a ⟶ b)] (hom : ∀ a b : C, a ⟶ b) :
    Codiscrete (nerve C) := by
  have uniq : ∀ (Z : SSet) (f g : Z ⟶ nerve C), (∀ v : Δ[0] ⟶ Z, v ≫ f = v ≫ g) → f = g :=
    fun Z f g h => nerve_hom_ext fun z => by
      simpa only [yonedaEquiv_symm_zero, const_comp, yonedaEquiv_const] using
        congrArg yonedaEquiv (h (yonedaEquiv.symm z))
  intro Z φ
  refine ⟨?_, uniq Z⟩
  let o : Z _⦋0⦌ → C := fun z => (yonedaEquiv (φ (const z))).obj 0
  let F : Z ⟶ nerve C :=
    { app := fun n => ↾fun σ =>
        ({ obj := fun i => o (Z.map (SimplexCategory.const ⦋0⦌ n.unop i).op σ)
           map := fun _ => hom _ _
           map_id := fun _ => Subsingleton.elim _ _
           map_comp := fun _ _ => Subsingleton.elim _ _ } : ComposableArrows C _)
      naturality := fun n m θ => by
        apply ConcreteCategory.hom_ext
        intro σ
        apply ComposableArrows.ext
        · intros; exact Subsingleton.elim _ _
        intro i
        change o (Z.map _ (Z.map θ σ)) = o (Z.map _ σ)
        rw [← Functor.map_comp_apply, ← Quiver.Hom.op_unop θ, ← op_comp,
          SimplexCategory.const_comp]
        rfl }
  refine ⟨F, fun v => uniq _ _ _ fun w => ?_⟩
  obtain rfl : w = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [Category.id_comp, Category.id_comp, eq_const_yonedaEquiv (v ≫ F),
    eq_const_yonedaEquiv (φ v)]
  congr 1
  refine ComposableArrows.ext₀ ?_
  change o (Z.map _ (yonedaEquiv v)) = _
  rw [map_zero_self]
  change (yonedaEquiv (φ (const (yonedaEquiv v)))).obj 0 = _
  rw [← eq_const_yonedaEquiv]

/-- In a codiscrete simplicial set every vertex is a zero object. -/
theorem Codiscrete.isZeroVertex {X : SSet.{w}} (hX : Codiscrete X) (z : X _⦋0⦌) :
    IsZeroVertex X z :=
  ⟨hX.isHomInitial z, fun w => hX.isHomInitial w z⟩

/-- Restriction `X^{Δ¹} ⟶ X^{Δ⁰}` to the vertex `i`, on a curried map. -/
theorem curry_comp_evVertex {W X : SSet.{w}} (k : Δ[1] ⊗ W ⟶ X) (i : Fin 2) :
    curry k ≫ X.evVertex i = curry (const (stdSimplex.obj₀Equiv.symm i) ▷ W ≫ k) := by
  ext n x
  apply Functor.functorHom_ext
  intro m g
  ext y
  rfl

/-- The constant map `X ⟶ X^{Δ⁰}` is `curry snd`. -/
theorem toEHomStdSimplexZero_eq_curry (X : SSet.{w}) :
    X.toEHomStdSimplexZero = curry (snd Δ[0] X) := by
  ext n x
  rfl

/-- A simplex all of whose faces come from degeneracies of `z` is constant at `z`. -/
theorem yonedaEquiv_symm_σ {X : SSet.{w}} {n : ℕ} (s : X _⦋n⦌) (i : Fin (n + 1)) (z : X _⦋0⦌)
    (h : yonedaEquiv.symm s = const z) : yonedaEquiv.symm (X.σ i s) = const z := by
  rw [← stdSimplex.σ_comp_yonedaEquiv_symm, h, comp_const]

/-- The naturality square of a cocone along `e`, from the legs `L` as a map. -/
theorem coconeSquare_eq {K X : SSet.{w}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌)
    (e : Δ[1] ⟶ K) {L : Δ[0] ⟶ (ihom K).obj (sHom Δ[1] X)}
    (h : yonedaEquiv.symm (coconeLegs c) = L) :
    coconeSquare c e = uncurry (lift e (stdSimplex.isTerminalObj₀.from _) ≫ uncurry L) := by
  subst h
  rfl

/-- A cocone whose legs are constant at `z` has naturality squares constant at `z`. -/
theorem coconeSquare_eq_const {K X : SSet.{w}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌)
    (e : Δ[1] ⟶ K) {M : Δ[0] ⟶ sHom Δ[1] X} {z : X _⦋0⦌} (hM : uncurry M = const z)
    (h : yonedaEquiv.symm (coconeLegs c) = curry (stdSimplex.isTerminalObj₀.from _ ≫ M)) :
    coconeSquare c e = const z := by
  refine (coconeSquare_eq c e h).trans ?_
  have key : uncurry (lift e (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      (stdSimplex.isTerminalObj₀.from (K ⊗ Δ[0]) ≫ M)) = const z := by
    have e1 : lift e (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        stdSimplex.isTerminalObj₀.from (K ⊗ Δ[0]) = stdSimplex.isTerminalObj₀.from Δ[1] :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    refine (congrArg uncurry ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ M) e1))).trans ?_
    exact (uncurry_natural_left _ _).trans ((congrArg (_ ≫ ·) hM).trans (comp_const _ _))
  exact (congrArg (fun k => uncurry (lift e (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ k))
    (uncurry_curry _)).trans key

/-- In a codiscrete simplicial set, the square of identities at a vertex `z` is a pushout
square. -/
theorem Codiscrete.isPushoutSquare_id {X : SSet.{w}} (hX : Codiscrete X) (z : X _⦋0⦌) :
    IsPushoutSquare (Edge.CompStruct.idComp (Edge.id z))
      (Edge.CompStruct.idComp (Edge.id z)) := by
  have hp : hornSpan (Edge.id z) (Edge.id z) = const z := by
    have h1 : yonedaEquiv.symm (Edge.id z).edge = const z :=
      yonedaEquiv_symm_σ z 0 z (yonedaEquiv_symm_zero z)
    refine horn₂₀.isPushout.hom_ext ?_ ?_
    · rw [hornSpan, horn₂₀.isPushout.inl_desc, h1, comp_const]
    · rw [hornSpan, horn₂₀.isPushout.inr_desc, h1, comp_const]
  have hz : (const z : Δ[0] ⟶ X) ≫ X.toEHomStdSimplexZero = curry (const z) := by
    rw [toEHomStdSimplexZero_eq_curry]
    erw [← curry_natural_left]
    rw [whiskerLeft_snd, comp_const]
  let M : Δ[0] ⟶ sHom Δ[1] X := curry (const z)
  have hM (i : Fin 2) : M ≫ X.evVertex i = curry (const z) := by
    erw [curry_comp_evVertex]
    rw [comp_const]
  let L : Δ[0] ⟶ (ihom (Λ[2, 0] : SSet.{w})).obj (sHom Δ[1] X) :=
    curry (stdSimplex.isTerminalObj₀.from _ ≫ M)
  have hL (i : Fin 2) : L ≫ (ihom (Λ[2, 0] : SSet.{w})).map (X.evVertex i) =
      curry (stdSimplex.isTerminalObj₀.from _ ≫ curry (const z)) := by
    rw [← curry_natural_right, Category.assoc, hM]
    rfl
  let P : Δ[0] ⟶ coconeSpace (hornSpan (Edge.id z) (Edge.id z)) :=
    pullback.lift L (const z) (by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, hL, Category.assoc, lift_fst, comp_const,
          ← yonedaEquiv_symm_zero, diagramVertex, Equiv.symm_apply_apply, hp]
        congr 1
        rw [← Category.assoc, comp_const,
          ← comp_const (stdSimplex.isTerminalObj₀.from ((Λ[2, 0] : SSet.{w}) ⊗ Δ[0])) z,
          Category.assoc, hz]
        rfl
      · rw [Category.assoc, lift_snd, hL, Category.assoc, lift_snd]
        refine ((curry_natural_left _ _).symm.trans ?_).symm
        erw [whiskerLeft_snd_assoc, hz]
        exact congrArg (fun k => curry (k ≫ _)) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have hsq (e : Δ[1] ⟶ (Λ[2, 0] : SSet.{w})) : coconeSquare (yonedaEquiv P) e = const z := by
    have : yonedaEquiv.symm (coconeLegs (yonedaEquiv P)) = L := by
      change yonedaEquiv.symm (yonedaEquiv (P ≫ pullback.fst _ _)) = L
      rw [Equiv.symm_apply_apply, pullback.lift_fst]
    exact coconeSquare_eq_const _ e (uncurry_curry _) this
  have h2 : yonedaEquiv.symm (X.σ 0 (X.σ 0 z)) = const z :=
    yonedaEquiv_symm_σ _ 0 z (yonedaEquiv_symm_σ z 0 z (yonedaEquiv_symm_zero z))
  have h2' : yonedaEquiv.symm (X.σ 1 (X.σ 0 z)) = const z :=
    yonedaEquiv_symm_σ _ 1 z (yonedaEquiv_symm_σ z 0 z (yonedaEquiv_symm_zero z))
  have ht (e : Δ[1] ⟶ (Λ[2, 0] : SSet.{w})) (i : Fin 2) (s : X _⦋2⦌)
      (hs : yonedaEquiv.symm s = const z) :
      squareTriangle (coconeSquare (yonedaEquiv P) e) i = s := by
    rw [squareTriangle, hsq, comp_const, ← hs, Equiv.apply_symm_apply]
  have hc : Codiscrete (coconeSpace (hornSpan (Edge.id z) (Edge.id z))) :=
    ((hX.exp Δ[1]).exp _).pullback hX (((hX.exp Δ[0]).exp _).tensor ((hX.exp Δ[0]).exp _))
  exact ⟨yonedaEquiv P, ht _ _ _ h2, ht _ _ _ h2', ht _ _ _ h2, ht _ _ _ h2',
    hc.isHomInitial _⟩

end SSet.ThomRModuleSanity

namespace CoordinateFree.LSmashStructure.SAlgebra.ThomRModuleSanity

open ModInfinityCategory SSet SSet.ThomRModuleSanity

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
  {R : L.SAlgebra} (𝓜 : R.ModInfinityCategory)

/-- The legs of a Thom spectrum run from the fibres of `f` to `Mf`: evaluated at `0` they are the
diagram `X^op ⟶ R-line ⟶ R-mod` of `f`, evaluated at `1` the constant diagram at `Mf`.
Catalogue: ht-def-algebraic-rigid-thom-spectrum-of-a-map-to-bgl1r. -/
theorem thomSpectrum_legs {X : SSet} {f : 𝓜.LineBundle X} (M : 𝓜.ThomSpectrum f) :
    ((ihom X.op).map (𝓜.carrier.evVertex 0)).app _ (coconeLegs M.cocone) =
        diagramVertex (LineBundle.toBundle f ≫ 𝓜.carrier.toEHomStdSimplexZero) ∧
      ((ihom X.op).map (𝓜.carrier.evVertex 1)).app _ (coconeLegs M.cocone) =
        (curry (snd X.op 𝓜.carrier ≫ 𝓜.carrier.toEHomStdSimplexZero)).app _ M.pt := by
  have h := pullback.condition
    (f := lift ((ihom X.op).map (𝓜.carrier.evVertex 0)) ((ihom X.op).map (𝓜.carrier.evVertex 1)))
    (g := lift (const (diagramVertex (LineBundle.toBundle f ≫ 𝓜.carrier.toEHomStdSimplexZero)))
      (curry (snd X.op 𝓜.carrier ≫ 𝓜.carrier.toEHomStdSimplexZero)))
  have h0 : (pullback.fst _ _ : coconeSpace (LineBundle.toBundle f) ⟶ _) ≫
      (ihom X.op).map (𝓜.carrier.evVertex 0) =
      const (diagramVertex (LineBundle.toBundle f ≫ 𝓜.carrier.toEHomStdSimplexZero)) := by
    simpa only [Category.assoc, lift_fst, comp_const] using h =≫ fst _ _
  have h1 : (pullback.fst _ _ : coconeSpace (LineBundle.toBundle f) ⟶ _) ≫
      (ihom X.op).map (𝓜.carrier.evVertex 1) =
      (pullback.snd _ _ : coconeSpace (LineBundle.toBundle f) ⟶ _) ≫
        curry (snd X.op 𝓜.carrier ≫ 𝓜.carrier.toEHomStdSimplexZero) := by
    simpa only [Category.assoc, lift_snd] using h =≫ snd _ _
  exact ⟨(congrArg (fun φ => φ.app _ M.cocone) h0).trans (const_app_zero _ _),
    congrArg (fun φ => φ.app _ M.cocone) h1⟩

/-- Degenerate case (the empty space): over a simplicial set with no vertices, an object of
`R`-mod is the Thom spectrum of the (unique) bundle of `R`-lines iff it is initial (`M∅ = 0`).
Catalogue: ht-def-algebraic-rigid-thom-spectrum-of-a-map-to-bgl1r. -/
theorem exists_thomSpectrum_pt_iff_of_isEmpty {X : SSet} [IsEmpty (X _⦋0⦌)]
    (f : 𝓜.LineBundle X) (z : 𝓜.carrier _⦋0⦌) :
    (∃ M : 𝓜.ThomSpectrum f, M.pt = z) ↔ IsHomInitial 𝓜.carrier z := by
  have : IsEmpty (X.op _⦋0⦌) := ⟨fun x => isEmptyElim (opObjEquiv x)⟩
  have := isIso_coconeSpace_snd_of_isInitial (isInitialOfIsEmpty X.op) (LineBundle.toBundle f)
  let e := asIso (pullback.snd _ _ : coconeSpace (LineBundle.toBundle f) ⟶ 𝓜.carrier)
  constructor
  · rintro ⟨M, rfl⟩
    exact isHomInitial_of_iso e M.isColimit
  · intro hz
    have hc : IsHomInitial _ (e.inv.app _ z) := by
      simpa only [Iso.symm_hom, Iso.inv_hom_id_app_apply] using isHomInitial_of_iso e.symm hz
    refine ⟨⟨e.inv.app _ z, hc⟩, ?_⟩
    change e.hom.app _ (e.inv.app _ z) = z
    simp only [Iso.inv_hom_id_app_apply]

/-- Along the identity of `BGL₁R = R-line`, the construction (3.22) is the Thom spectrum.
Catalogue: ht-con-functor-from-spaces-over-bgl1r-to-r-modules-associated-to-a. -/
theorem thomSpectrumAlong_id {X : SSet} (f : 𝓜.LineBundle X) :
    𝓜.ThomSpectrumAlong (𝟙 _) f = 𝓜.ThomSpectrum f := by
  change 𝓜.ThomSpectrum (f ≫ 𝟙 _) = _
  rw [Category.comp_id]

/-- Along the constant self-map at `R`, every space over `BGL₁R` is sent to the Thom spectrum of
the trivial bundle of `R`-lines (constant at `R`): the construction does use `k`.
Catalogue: ht-con-functor-from-spaces-over-bgl1r-to-r-modules-associated-to-a. -/
theorem thomSpectrumAlong_const {X : SSet} (f : 𝓜.LineBundle X) :
    𝓜.ThomSpectrumAlong (const 𝓜.unitLine) f =
      𝓜.ThomSpectrum (const 𝓜.unitLine : 𝓜.LineBundle X) :=
  rfl

/-- Composition: the construction along `k ≫ k'` at `f` is the construction along `k'` at the
space `f ≫ k` over `BGL₁R` (first `k`, then `k'`).
Catalogue: ht-con-functor-from-spaces-over-bgl1r-to-r-modules-associated-to-a. -/
theorem thomSpectrumAlong_comp {X : SSet} (k k' : (𝓜.lines : SSet) ⟶ (𝓜.lines : SSet))
    (f : 𝓜.LineBundle X) :
    𝓜.ThomSpectrumAlong (k ≫ k') f = 𝓜.ThomSpectrumAlong k' (f ≫ k) := by
  change 𝓜.ThomSpectrum (f ≫ k ≫ k') = 𝓜.ThomSpectrum ((f ≫ k) ≫ k')
  rw [Category.assoc]

/-- Variance of twisted cohomology: a point of `R^f(X) = Map_R(Mf, R)` is a map from `Mf` to `R`.
Catalogue: ht-def-twisted-r-cohomology. -/
theorem twistedCohomology_path {X : SSet} {f : 𝓜.LineBundle X} (M : 𝓜.ThomSpectrum f)
    (p : M.twistedCohomology _⦋0⦌) : pathSource p = M.pt ∧ pathTarget p = 𝓜.unit :=
  ⟨pathSource_eq p, pathTarget_eq p⟩

/-- Variance of twisted homology: a point of `R_f(X) = Map_R(R, Mf)` is a map from `R` to `Mf`.
Catalogue: ht-def-twisted-r-cohomology. -/
theorem twistedHomology_path {X : SSet} {f : 𝓜.LineBundle X} (M : 𝓜.ThomSpectrum f)
    (p : M.twistedHomology _⦋0⦌) : pathSource p = 𝓜.unit ∧ pathTarget p = M.pt :=
  ⟨pathSource_eq p, pathTarget_eq p⟩

/-- Degenerate case (the empty space): the twisted `R`-cohomology of a simplicial set with no
vertices is contractible (`R^*_f(∅) = 0`), whatever the bundle.
Catalogue: ht-def-twisted-r-cohomology. -/
theorem twistedCohomology_contractible_of_isEmpty {X : SSet} [IsEmpty (X _⦋0⦌)]
    {f : 𝓜.LineBundle X} (M : 𝓜.ThomSpectrum f) : trivialFibrations (toUnit M.twistedCohomology) :=
  (exists_thomSpectrum_pt_iff_of_isEmpty 𝓜 f M.pt).1 ⟨M, rfl⟩ 𝓜.unit

/-- The action of the Thom spectrum on a map `g` over `R`-line is contractible: the induced edges
`Mf' ⟶ Mf` under the cocones form a contractible space, since `M'` is a colimit.
Catalogue: ht-def-algebraic-rigid-thom-spectrum-of-a-map-to-bgl1r. -/
theorem thomSpectrum_map_contractible {X Y : SSet} (g : Y ⟶ X) {f : 𝓜.LineBundle X}
    {f' : 𝓜.LineBundle Y} (hg : opFunctor.map g ≫ f = f') (M' : 𝓜.ThomSpectrum f')
    (M : 𝓜.ThomSpectrum f) : trivialFibrations (toUnit (ThomSpectrum.map g hg M' M)) :=
  M'.isColimit _

/-- Degenerate case (the empty space): over a simplicial set with no vertices, along any `k`, an
object of `R`-mod is the value of the construction (3.22) iff it is initial.
Catalogue: ht-con-functor-from-spaces-over-bgl1r-to-r-modules-associated-to-a. -/
theorem exists_thomSpectrumAlong_pt_iff_of_isEmpty (k : (𝓜.lines : SSet) ⟶ (𝓜.lines : SSet))
    {X : SSet} [IsEmpty (X _⦋0⦌)] (f : 𝓜.LineBundle X) (z : 𝓜.carrier _⦋0⦌) :
    (∃ M : 𝓜.ThomSpectrumAlong k f, M.pt = z) ↔ IsHomInitial 𝓜.carrier z :=
  exists_thomSpectrum_pt_iff_of_isEmpty 𝓜 (f ≫ k) z

/-- The action of the construction (3.22) on a map over `R`-line is contractible.
Catalogue: ht-con-functor-from-spaces-over-bgl1r-to-r-modules-associated-to-a. -/
theorem thomSpectrumAlong_map_contractible (k : (𝓜.lines : SSet) ⟶ (𝓜.lines : SSet))
    {X Y : SSet} (g : Y ⟶ X) {f : 𝓜.LineBundle X} {f' : 𝓜.LineBundle Y}
    (hg : opFunctor.map g ≫ f = f') (M' : 𝓜.ThomSpectrumAlong k f')
    (M : 𝓜.ThomSpectrumAlong k f) :
    trivialFibrations (toUnit (ThomSpectrumAlong.map k g hg M' M)) :=
  M'.isColimit _

/-- Degree `0` of twisted cohomology is `R^f(X) = Map_R(Mf, R)` (`Σ^0 R = R`).
Catalogue: ht-def-twisted-r-cohomology. -/
theorem twistedCohomologyDeg_zero {X : SSet} {f : 𝓜.LineBundle X} (S : 𝓜.Suspensions)
    (M : 𝓜.ThomSpectrum f) : M.twistedCohomologyDeg S 0 = M.twistedCohomology := by
  rw [ThomSpectrum.twistedCohomologyDeg, S.obj_zero, ThomSpectrum.twistedCohomology]

/-- Degree `0` of twisted homology is `R_f(X) = Map_R(R, Mf)` (`Σ^0 R = R`).
Catalogue: ht-def-twisted-r-cohomology. -/
theorem twistedHomologyDeg_zero {X : SSet} {f : 𝓜.LineBundle X} (S : 𝓜.Suspensions)
    (M : 𝓜.ThomSpectrum f) : M.twistedHomologyDeg S 0 = M.twistedHomology := by
  rw [ThomSpectrum.twistedHomologyDeg, S.obj_zero, ThomSpectrum.twistedHomology]

/-- Degenerate case (the empty space): every degree `R^n_f(∅)`, `n ∈ ℤ`, of twisted cohomology of
a simplicial set with no vertices is contractible, positive degrees included.
Catalogue: ht-def-twisted-r-cohomology. -/
theorem twistedCohomologyDeg_contractible_of_isEmpty {X : SSet} [IsEmpty (X _⦋0⦌)]
    {f : 𝓜.LineBundle X} (S : 𝓜.Suspensions) (M : 𝓜.ThomSpectrum f) (n : ℤ) :
    trivialFibrations (toUnit (M.twistedCohomologyDeg S n)) :=
  (exists_thomSpectrum_pt_iff_of_isEmpty 𝓜 f M.pt).1 ⟨M, rfl⟩ (S.obj n)

end CoordinateFree.LSmashStructure.SAlgebra.ThomRModuleSanity

namespace CoordinateFree.ThomRModuleDegenerate

open LSmashStructure SAlgebra ModInfinityCategory CentralDegenerate TrivializationDegenerate
  SSet.ThomRModuleSanity

/-- The empty simplicial set. -/
def emptySSet : SSet.{w} := (Functor.const _).obj PEmpty

instance : IsEmpty (emptySSet.{w} _⦋0⦌) := inferInstanceAs (IsEmpty PEmpty)

/-- Degenerate witness: the Thom spectrum of the trivial bundle of `R`-lines over the empty
simplicial set, in the degenerate `R`-mod; its apex is `R`. -/
def thomSpectrumDegenerate :
    modInfinityCategory.ThomSpectrum
      (SSet.const modInfinityCategory.unitLine : modInfinityCategory.LineBundle emptySSet) :=
  ((ThomRModuleSanity.exists_thomSpectrum_pt_iff_of_isEmpty _ _ modInfinityCategory.unit).2
    (isHomInitial_nerve (C := trivialSAlgebra.Mod)
      (fun _ _ => ObjectProperty.homMk ⟨algHom _ _, Subsingleton.elim _ _⟩) _)).choose

/-- The degenerate `R`-mod is codiscrete (every hom-set of its modules is a singleton). -/
theorem codiscrete_carrier : Codiscrete modInfinityCategory.carrier :=
  codiscrete_nerve (C := trivialSAlgebra.Mod)
    (fun _ _ => ObjectProperty.homMk ⟨algHom _ _, Subsingleton.elim _ _⟩)

/-- Degenerate witness: the suspension datum `Σ^n R = R` for every `n ∈ ℤ` in the degenerate
`R`-mod, each `Σ^{n+1} R` the pushout of `R ⟵ R ⟶ R` along identities, `R` a zero object. -/
def suspensionsDegenerate : modInfinityCategory.Suspensions where
  obj _ := modInfinityCategory.unit
  obj_zero := rfl
  isSuspension _ := ⟨modInfinityCategory.unit, modInfinityCategory.unit, SSet.Edge.id _,
    SSet.Edge.id _, SSet.Edge.id _, SSet.Edge.id _, SSet.Edge.id _,
    SSet.Edge.CompStruct.idComp _, SSet.Edge.CompStruct.idComp _,
    codiscrete_carrier.isZeroVertex _, codiscrete_carrier.isZeroVertex _,
    codiscrete_carrier.isPushoutSquare_id _⟩

end CoordinateFree.ThomRModuleDegenerate


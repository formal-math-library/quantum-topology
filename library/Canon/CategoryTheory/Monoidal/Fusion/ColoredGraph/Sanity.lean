import Canon.CategoryTheory.Monoidal.Fusion.ColoredGraph
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Canon.Lemmas.CategoryTheory.TwistedLine
import Canon.Models.SkeletalVecG
import Canon.Models.MatVec
import Canon.Models.MatVecStateSum.Entries
import Canon.Models.MatVecStateSum.CycleLists

section

open CategoryTheory MonoidalCategory SphericalGraph

universe w v u

lemma orbitCount_le_one_of_transitive (σ : Equiv.Perm (Fin 4)) (G : Subgroup (Equiv.Perm (Fin 4)))
    (hσ : σ ∈ G) (h : ∀ x y : Fin 4, ∃ n : Fin 4, (σ ^ (n : ℕ)) y = x) : orbitCount G ≤ 1 := by
  unfold orbitCount
  rw [Finite.card_le_one_iff_subsingleton]
  constructor
  rintro ⟨x⟩ ⟨y⟩
  obtain ⟨n, hn⟩ := h x y
  exact Quotient.sound ⟨⟨σ ^ (n : ℕ), G.pow_mem hσ n⟩, hn⟩

theorem exists_sphericalGraph_empty : ∃ Γ : SphericalGraph Empty, Γ.rotation = 1 :=
  ⟨{ edgeInv := 1, edgeInv_edgeInv := fun h => h.elim, edgeInv_ne := fun h => h.elim,
     rotation := 1, isOut := fun h => h.elim, isOut_edgeInv := fun h => h.elim,
     euler := by simp only [orbitCount, Nat.card_of_isEmpty, add_zero, mul_zero] }, rfl⟩

theorem not_exists_sphericalGraph_interlacedLoops : ¬ ∃ Γ : SphericalGraph (Fin 4),
    Γ.edgeInv = Equiv.swap 0 2 * Equiv.swap 1 3 ∧ Γ.rotation = finRotate 4 := by
  rintro ⟨Γ, hα, hρ⟩
  have hV := orbitCount_le_one_of_transitive (finRotate 4) _ (Subgroup.mem_zpowers _) (by decide)
  have hF := orbitCount_le_one_of_transitive (finRotate 4 * (Equiv.swap 0 2 * Equiv.swap 1 3)) _
    (Subgroup.mem_zpowers _) (by decide)
  have hK : 0 < orbitCount (Subgroup.closure {Γ.edgeInv, Γ.rotation}) := Nat.card_pos
  have he := Γ.euler
  rw [hα, hρ] at he hK
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at he
  omega

/-- An involution is required of the edges: six darts in one cycle are the edges of no graph. -/
theorem not_exists_sphericalGraph_sixCycle : ¬ ∃ Γ : SphericalGraph (Fin 6),
    Γ.edgeInv = finRotate 6 := by
  rintro ⟨Γ, hα⟩
  have h := Γ.edgeInv_edgeInv 0
  rw [hα] at h
  exact absurd h (by decide)

namespace SphericalGraph

theorem orbitCount_eq_one {H : Type} [Finite H] (G : Subgroup (Equiv.Perm H)) (x₀ : H)
    (h : ∀ y, ∃ g ∈ G, g y = x₀) : orbitCount G = 1 := by
  unfold orbitCount
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk _ x₀⟩⟩
  induction a using Quotient.inductionOn with | h y => ?_
  induction b using Quotient.inductionOn with | h z => ?_
  obtain ⟨g, hg, e⟩ := h y
  obtain ⟨g', hg', e'⟩ := h z
  apply Quotient.sound
  refine ⟨⟨g⁻¹ * g', G.mul_mem (G.inv_mem hg) hg'⟩, ?_⟩
  show (g⁻¹ * g') z = y
  rw [Equiv.Perm.mul_apply, e', ← e]
  exact g.symm_apply_apply y

theorem orbitCount_of_isEmpty {H : Type} [IsEmpty H] (G : Subgroup (Equiv.Perm H)) :
    orbitCount G = 0 := by
  unfold orbitCount
  have : IsEmpty (MulAction.orbitRel.Quotient G H) := ⟨fun q => isEmptyElim q.out⟩
  exact Nat.card_of_isEmpty

theorem orbitCount_bot {H : Type} : orbitCount (⊥ : Subgroup (Equiv.Perm H)) = Nat.card H := by
  unfold orbitCount
  refine (Nat.card_congr (Equiv.ofBijective
    (fun x : H => Quotient.mk (MulAction.orbitRel (⊥ : Subgroup (Equiv.Perm H)) H) x)
    ⟨fun a b hab => ?_, Quotient.mk_surjective⟩)).symm
  obtain ⟨⟨g, hg⟩, e⟩ := Quotient.exact hab
  rw [Subgroup.mem_bot] at hg
  subst hg
  exact e.symm

def emptyGraph : SphericalGraph Empty :=
  ⟨1, fun h => h.elim, fun h => h.elim, 1, fun _ => true, fun h => h.elim, by
    simp only [orbitCount_of_isEmpty, Nat.card_of_isEmpty, add_zero, mul_zero]⟩

def emptyColoring (C : Type*) : Coloring C emptyGraph :=
  ⟨fun h => h.elim, fun _ => false, fun h => h.elim, fun s => s.elim⟩

private def flip₂ : Equiv.Perm Bool := Equiv.swap false true

def flowerGraph : SphericalGraph Bool :=
  ⟨flip₂, by decide, by decide, flip₂, fun b => b, by decide, by
    have h1 : orbitCount (Subgroup.zpowers flip₂) = 1 :=
      orbitCount_eq_one _ true fun y => by
        cases y
        · exact ⟨flip₂, Subgroup.mem_zpowers _, by decide⟩
        · exact ⟨1, Subgroup.one_mem _, rfl⟩
    have h2 : orbitCount (Subgroup.closure {flip₂, flip₂}) = 1 :=
      orbitCount_eq_one _ true fun y => by
        cases y
        · exact ⟨flip₂, Subgroup.subset_closure (Set.mem_insert _ _), by decide⟩
        · exact ⟨1, Subgroup.one_mem _, rfl⟩
    have h3 : flip₂ * flip₂ = 1 := Equiv.swap_mul_self _ _
    rw [h1, h2, h3, Subgroup.zpowers_one_eq_bot, orbitCount_bot, Nat.card_eq_fintype_card,
      Fintype.card_bool]⟩

def flowerColoring {C : Type*} (X : C) : Coloring C flowerGraph :=
  ⟨fun _ => X, fun b => b,
    fun h => ⟨true, rfl, by
      cases h
      · exact ⟨1, by decide⟩
      · exact Equiv.Perm.SameCycle.refl _ _⟩,
    fun s t hs ht _ => by
      cases s <;> cases t <;>
        first | rfl | exact absurd hs (by decide) | exact absurd ht (by decide)⟩

theorem flower_signedColors {C : Type*} [Category C] [MonoidalCategory C]
    [LeftRigidCategory C] (X : C) :
    flowerGraph.signedColors (flowerColoring X).color true =
      [signedObj X true, signedObj X false] := by
  unfold signedColors
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : Function.minimalPeriod flowerGraph.rotation true = 2 :=
    Function.minimalPeriod_eq_prime (f := ⇑flowerGraph.rotation) (x := true)
      (by show flowerGraph.rotation (flowerGraph.rotation true) = true; decide)
      (by show ¬ flowerGraph.rotation true = true; decide)
  rw [hp]
  rfl

def segmentGraph : SphericalGraph Bool :=
  ⟨flip₂, by decide, by decide, 1, fun b => b, by decide, by
    have h2 : orbitCount (Subgroup.zpowers (1 * flip₂)) = 1 :=
      orbitCount_eq_one _ true fun y => by
        cases y
        · exact ⟨1 * flip₂, Subgroup.mem_zpowers _, by decide⟩
        · exact ⟨1, Subgroup.one_mem _, rfl⟩
    have h3 : orbitCount (Subgroup.closure {flip₂, (1 : Equiv.Perm Bool)}) = 1 :=
      orbitCount_eq_one _ true fun y => by
        cases y
        · exact ⟨flip₂, Subgroup.subset_closure (Set.mem_insert _ _), by decide⟩
        · exact ⟨1, Subgroup.one_mem _, rfl⟩
    rw [h2, h3, Subgroup.zpowers_one_eq_bot, orbitCount_bot, Nat.card_eq_fintype_card,
      Fintype.card_bool]⟩

def segmentColoring {C : Type*} (X : C) : Coloring C segmentGraph :=
  ⟨fun _ => X, fun _ => true, fun h => ⟨h, rfl, Equiv.Perm.SameCycle.refl _ _⟩,
    fun _ _ _ _ hst => Equiv.Perm.sameCycle_one.mp hst⟩

theorem segment_minimalPeriod (h : Bool) : Function.minimalPeriod segmentGraph.rotation h = 1 := by
  show Function.minimalPeriod ⇑(1 : Equiv.Perm Bool) h = 1
  rw [Equiv.Perm.coe_one, Function.minimalPeriod_id]

theorem segment_signedColors_true {C : Type*} [Category C] [MonoidalCategory C]
    [LeftRigidCategory C] (X : C) :
    segmentGraph.signedColors (segmentColoring X).color true = [X] := by
  unfold signedColors
  rw [segment_minimalPeriod]
  rfl

theorem segment_signedColors_false {C : Type*} [Category C] [MonoidalCategory C]
    [LeftRigidCategory C] (X : C) :
    segmentGraph.signedColors (segmentColoring X).color false = [(ᘁX : C)] := by
  unfold signedColors
  rw [segment_minimalPeriod]
  rfl

theorem segment_edgeColor {C : Type*} (color : Bool → C) (h : Bool) :
    segmentGraph.edgeColor color h = color true := by
  cases h <;> rfl

theorem deg_signedObj_true {k : Type} [Field k] {G : Type} [Group G] {χ : G →* kˣ}
    (X : TwistedLine k G χ) : (signedObj X true).deg = X.deg := rfl

theorem deg_signedObj_false {k : Type} [Field k] {G : Type} [Group G] {χ : G →* kˣ}
    (X : TwistedLine k G χ) : (signedObj X false).deg = X.deg⁻¹ := rfl

theorem deg_signedObj_zmod3 :
    (signedObj (⟨Multiplicative.ofAdd 1⟩ : TwistedLine ℚ (Multiplicative (ZMod 3)) 1) true).deg =
        Multiplicative.ofAdd 1 ∧
      (signedObj (⟨Multiplicative.ofAdd 1⟩ : TwistedLine ℚ (Multiplicative (ZMod 3)) 1) false).deg =
        Multiplicative.ofAdd 2 :=
  ⟨rfl, by decide⟩

theorem signedObj_zmod3_ne :
    signedObj (⟨Multiplicative.ofAdd 1⟩ : TwistedLine ℚ (Multiplicative (ZMod 3)) 1) true ≠
      signedObj ⟨Multiplicative.ofAdd 1⟩ false := fun e =>
  absurd (congrArg TwistedLine.deg e) (by decide)

end SphericalGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

theorem twistedMultiplicityFunctor_zero (Y : Center C) (V : Fin 0 → C) :
    ((twistedMultiplicityFunctor k Y 0).obj V : Type v) = (𝟙_ C ⟶ Y.1) := rfl

theorem twistedMultiplicityFunctor_one (Y : Center C) (V : Fin 1 → C) :
    ((twistedMultiplicityFunctor k Y 1).obj V : Type v) = (𝟙_ C ⟶ Y.1 ⊗ V 0) := rfl

theorem twistedMultiplicityFunctor_map_one (Y : Center C) {V W : Fin 1 → C} (f : V ⟶ W)
    (φ : 𝟙_ C ⟶ Y.1 ⊗ V 0) :
    ((twistedMultiplicityFunctor k Y 1).map f).hom φ = φ ≫ Y.1 ◁ f 0 := by
  change φ ≫ (𝟙 Y.1 ⊗ₘ f 0) = φ ≫ Y.1 ◁ f 0
  simp only [Fin.isValue, id_tensorHom]

variable [LeftRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

theorem twistedMultiplicityRotation_tensorUnit (l : List C) (B : C) (q : B ≅ ᘁ(ᘁB : C))
    (φ : TwistedMultiplicitySpace (𝟙_ (Center C)) (l ++ [B])) :
    twistedMultiplicityRotation k (𝟙_ (Center C)) l B q φ =
      rotateMultiplicity k (𝟙_ C :: l) B q φ ≫ B ◁ (tensorListAppendIso [𝟙_ C] l).hom ≫
        (α_ B (𝟙_ C) (tensorList l)).inv ≫ ((ρ_ B).hom ≫ (λ_ B).inv) ▷ tensorList l ≫
        (α_ (𝟙_ C) B (tensorList l)).hom ≫ 𝟙_ C ◁ (tensorListAppendIso [B] l).inv := by
  rfl

theorem twistedMultiplicityRotation_single (Y : Center C) (B : C) (q : B ≅ ᘁ(ᘁB : C))
    (φ : TwistedMultiplicitySpace Y ([] ++ [B])) :
    twistedMultiplicityRotation k Y [] B q φ =
      rotateMultiplicity k [Y.1] B q φ ≫ (Y.2.β B).inv := by
  have key : B ◁ (tensorListAppendIso [Y.1] []).hom ≫ (α_ B Y.1 (tensorList [])).inv ≫
      (Y.2.β B).inv ▷ tensorList [] ≫ (α_ Y.1 B (tensorList [])).hom ≫
      Y.1 ◁ (tensorListAppendIso [B] []).inv = (Y.2.β B).inv := by
    simp only [List.cons_append, List.nil_append, tensorList_singleton, tensorList_nil,
      tensorListAppendIso, Iso.symm_hom, whiskerLeft_rightUnitor_inv, whiskerRight_id,
      Iso.symm_inv, whiskerLeft_rightUnitor, Iso.hom_inv_id_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  exact congrArg (rotateMultiplicity k [Y.1] B q φ ≫ ·) key

theorem twistedMultiplicityRotation_comp_halfBraiding (Y : Center C) (B : C)
    (q : B ≅ ᘁ(ᘁB : C)) (φ : 𝟙_ C ⟶ Y.1 ⊗ B) :
    (twistedMultiplicityRotation k Y [] B q φ : 𝟙_ C ⟶ Y.1 ⊗ B) ≫ (Y.2.β B).hom =
      (rotateMultiplicity k [Y.1] B q φ : 𝟙_ C ⟶ B ⊗ Y.1) := by
  refine (congrArg (· ≫ (Y.2.β B).hom) (twistedMultiplicityRotation_single k Y B q φ)).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg _ (Iso.inv_hom_id _)).trans (Category.comp_id _))

namespace ColoredGraphSanity

theorem multiplicityRotation_bijective (l : List C) (B : C) (p : B ≅ (ᘁ(ᘁB : C) : C)) :
    Function.Bijective (rotateMultiplicity k l B p) := by
  have post {X Y Z : C} (e : Y ≅ Z) : Function.Bijective (fun x : X ⟶ Y => x ≫ e.hom) :=
    ⟨fun _ _ h => (cancel_mono e.hom).mp h, fun y => ⟨y ≫ e.inv,
      by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩⟩
  have core (L M : C) (e : B ⊗ L ≅ M) : Function.Bijective (fun ψ : 𝟙_ C ⟶ L ⊗ B =>
      η_ (ᘁ(ᘁB : C) : C) (ᘁB : C) ≫ (ᘁ(ᘁB : C) : C) ◁ ((λ_ (ᘁB : C)).inv ≫ ψ ▷ (ᘁB : C) ≫
        (α_ L B (ᘁB : C)).hom ≫ L ◁ ε_ (ᘁB : C) B ≫ (ρ_ L).hom) ≫ p.inv ▷ L ≫ e.hom) := by
    have h : (fun ψ : 𝟙_ C ⟶ L ⊗ B =>
        η_ (ᘁ(ᘁB : C) : C) (ᘁB : C) ≫ (ᘁ(ᘁB : C) : C) ◁ ((λ_ (ᘁB : C)).inv ≫ ψ ▷ (ᘁB : C) ≫
          (α_ L B (ᘁB : C)).hom ≫ L ◁ ε_ (ᘁB : C) B ≫ (ρ_ L).hom) ≫ p.inv ▷ L ≫ e.hom) =
        (Iso.refl _).homCongr (whiskerRightIso p.symm L ≪≫ e) ∘
        tensorLeftHomEquiv (𝟙_ C) (ᘁ(ᘁB : C) : C) (ᘁB : C) L ∘
        (λ_ (ᘁB : C) ≪≫ (ρ_ (ᘁB : C)).symm).homCongr (Iso.refl L) ∘
        (tensorRightHomEquiv (𝟙_ C) (ᘁB : C) B L).symm := by
      funext ψ
      simp only [Function.comp_apply, Iso.homCongr_apply, tensorRightHomEquiv,
        tensorLeftHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Iso.trans_hom, Iso.trans_inv,
        Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerRightIso_hom]
      monoidal
    rw [h]
    exact (Equiv.bijective _).comp <| (Equiv.bijective _).comp <|
      (Equiv.bijective _).comp (Equiv.bijective _)
  exact (core (tensorList l) _ (tensorListAppendIso [B] l).symm).comp
    (post (tensorListAppendIso l [B]))

end ColoredGraphSanity

theorem twistedMultiplicityRotation_bijective (Y : Center C) (l : List C) (B : C)
    (q : B ≅ ᘁ(ᘁB : C)) : Function.Bijective (twistedMultiplicityRotation k Y l B q) := by
  have post {X Y Z : C} (e : Y ≅ Z) : Function.Bijective (fun x : X ⟶ Y => x ≫ e.hom) :=
    ⟨fun _ _ h => (cancel_mono e.hom).mp h, fun y => ⟨y ≫ e.inv,
      by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩⟩
  have h : ⇑(twistedMultiplicityRotation k Y l B q) =
      (fun x => x ≫ (whiskerLeftIso B (tensorListAppendIso [Y.1] l) ≪≫
        (α_ B Y.1 (tensorList l)).symm ≪≫ whiskerRightIso (Y.2.β B).symm (tensorList l) ≪≫
        α_ Y.1 B (tensorList l) ≪≫ whiskerLeftIso Y.1 (tensorListAppendIso [B] l).symm).hom) ∘
      rotateMultiplicity k (Y.1 :: l) B q := by
    funext φ
    rfl
  rw [h]
  exact (post _).comp (ColoredGraphSanity.multiplicityRotation_bijective k _ B q)

omit [Preadditive C] [MonoidalPreadditive C] in
theorem SphericalGraph.Coloring.signedColors_eq_of_isOut {H : Type} [Finite H]
    (Γ : SphericalGraph H) (c c' : Γ.Coloring C)
    (hc : ∀ h, Γ.isOut h = true → c'.color h = c.color h) (h : H) :
    Γ.signedColors c'.color h = Γ.signedColors c.color h := by
  unfold signedColors edgeColor
  congr 1
  funext n
  rcases Bool.eq_false_or_eq_true (Γ.isOut ((Γ.rotation ^ n) h)) with ho | ho
  · rw [ho, cond_true, cond_true, hc _ ho]
  · rw [ho, cond_false, cond_false, hc _ (by rw [Γ.isOut_edgeInv, ho]; rfl)]

variable (p : ∀ X : C, X ≅ ᘁ(ᘁX : C))

theorem rtEvaluation_eval_empty (E : RTEvaluation C k p) (Γ : SphericalGraph Empty)
    (c : Γ.Coloring C) (φ : Γ.Coupons c) : E.eval Γ c φ = 𝟙 (𝟙_ C) :=
  E.eval_empty Γ c φ

namespace SphericalGraph

theorem eval_flowerGraph (E : RTEvaluation C k p) (X : C)
    (φ : flowerGraph.Coupons (flowerColoring X)) :
    E.eval flowerGraph (flowerColoring X) φ =
      φ true rfl ≫ eqToHom (congrArg tensorList (flower_signedColors X)) ≫ legCap p X true := by
  have hR : flowerGraph.IsEdgeRemoval emptyGraph (Empty.elim : Empty → Bool) true φ
      (fun s => s.elim : emptyGraph.Coupons (emptyColoring C)) := by
    refine ⟨fun a => a.elim, ?_, funext fun a => a.elim, fun h => h.elim⟩
    ext b
    cases b <;> decide
  rw [E.eval_flower flowerGraph emptyGraph Empty.elim true (flowerColoring X) (emptyColoring C)
    φ (fun s => s.elim) rfl (flower_signedColors X) hR rfl (by decide), E.eval_empty,
    Category.comp_id]
  rfl

theorem eval_segmentGraph (E : RTEvaluation C k p) (X : C)
    (φ : segmentGraph.Coupons (segmentColoring X)) :
    E.eval segmentGraph (segmentColoring X) φ =
      compositionMap k [] [] X
        (φ true rfl ≫ eqToHom (congrArg tensorList (segment_signedColors_true X)))
        (φ false rfl ≫ eqToHom (congrArg tensorList (segment_signedColors_false X))) := by
  have hR : segmentGraph.IsEdgeRemoval emptyGraph (Empty.elim : Empty → Bool) true φ
      (fun s => s.elim : emptyGraph.Coupons (emptyColoring C)) := by
    refine ⟨fun a => a.elim, ?_, funext fun a => a.elim, fun h => h.elim⟩
    ext b
    cases b <;> decide
  rw [E.eval_segment segmentGraph emptyGraph Empty.elim true (segmentColoring X)
    (emptyColoring C) φ (fun s => s.elim) X rfl rfl (segment_signedColors_true X)
    (segment_signedColors_false X) hR rfl rfl rfl, E.eval_empty]
  exact Category.comp_id _

end SphericalGraph

omit [Preadditive C] [MonoidalPreadditive C] in
theorem crossingCoupon_tensorUnit (X : C) (b : Bool) :
    crossingCoupon p (𝟙_ (Center C)) X b =
      η_ (ᘁ(𝟙_ (Center C)).1 : C) (𝟙_ (Center C)).1 ≫ (ᘁ(𝟙_ (Center C)).1 : C) ◁
        ((λ_ (𝟙_ (Center C)).1).inv ≫ legCup p X b ▷ (𝟙_ (Center C)).1 ≫ (α_ _ _ _).hom ≫
          signedObj X b ◁ ((ρ_ (signedObj X (!b))).hom ≫ (λ_ (signedObj X (!b))).inv)) :=
  rfl

omit [Preadditive C] [MonoidalPreadditive C] in
theorem crossingCoupon_comp_halfBraiding (Y : Center C) (X : C) (b : Bool) :
    (crossingCoupon p Y X b :
        𝟙_ C ⟶ (ᘁY.1 : C) ⊗ (signedObj X b ⊗ (Y.1 ⊗ signedObj X (!b)))) ≫
      (ᘁY.1 : C) ◁ signedObj X b ◁ (Y.2.β (signedObj X (!b))).hom =
    η_ (ᘁY.1 : C) Y.1 ≫ (ᘁY.1 : C) ◁ ((λ_ Y.1).inv ≫ legCup p X b ▷ Y.1 ≫
      (α_ _ _ _).hom) := by
  obtain ⟨Y, β⟩ := Y
  change (η_ (ᘁY : C) Y ≫ (ᘁY : C) ◁ ((λ_ Y).inv ≫ legCup p X b ▷ Y ≫
      (α_ _ _ _).hom ≫ signedObj X b ◁ (β.β (signedObj X (!b))).inv) :
        𝟙_ C ⟶ (ᘁY : C) ⊗ (signedObj X b ⊗ (Y ⊗ signedObj X (!b)))) ≫
      (ᘁY : C) ◁ signedObj X b ◁ (β.β (signedObj X (!b))).hom = _
  simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
    Category.comp_id]

omit [Preadditive C] [MonoidalPreadditive C] in
theorem SphericalGraphWithArcs.not_exists_crossing_valence_two {H : Type} [Finite H] :
    ¬ ∃ (G : SphericalGraphWithArcs C H) (h : H), G.isCrossing h ∧ G.coloring.isStart h ∧
      Function.minimalPeriod G.graph.rotation h = 2 := by
  rintro ⟨G, h, hc, hs, h2⟩
  have e := congrArg List.length (G.signedColors_crossing h hc hs)
  simp only [signedColors, List.length_map, List.length_range, h2, List.length_cons,
    List.length_nil] at e
  omega

theorem SphericalGraphWithArcs.not_exists_closedArcAroundVertex :
    ∀ (D : Type 1) [Category.{0} D] [MonoidalCategory D] [LeftRigidCategory D],
      ¬ ∃ G : SphericalGraphWithArcs D (Fin 6),
        G.graph.edgeInv = Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5 ∧
        G.graph.rotation = Equiv.swap 5 1 * Equiv.swap 1 4 * Equiv.swap 4 2 ∧
        G.isCrossing = fun h => decide (h = 1 ∨ h = 2 ∨ h = 4 ∨ h = 5) := by
  rintro D _ _ _ ⟨G, he, hr, hc⟩
  obtain ⟨n, hn⟩ := G.strand_ends 4
  have hfix : ∀ m : ℕ, (fun x => G.graph.edgeInv (G.graph.rotation (G.graph.rotation x)))^[m]
      (G.graph.edgeInv 4) = 5 := by
    intro m
    induction m with
    | zero => rw [Function.iterate_zero_apply, he]; decide
    | succ m ih => rw [Function.iterate_succ_apply', ih, he, hr]; decide
  rw [hfix, hc] at hn
  exact absurd hn (by decide)

/-- No edge is half an arc: on two darts, which are exchanged by the involution of edges, one of
them cannot be an arc and the other an edge of the underlying graph. -/
theorem SphericalGraphWithArcs.not_exists_halfArc :
    ∀ (D : Type) [Category.{0} D] [MonoidalCategory D] [LeftRigidCategory D],
      ¬ ∃ G : SphericalGraphWithArcs D Bool, G.isArc = fun h => h := by
  rintro D _ _ _ ⟨G, hG⟩
  have hne := G.graph.edgeInv_ne true
  have h := G.isArc_edgeInv true
  rw [hG] at h
  exact hne h

theorem SphericalGraphWithArcs.eval_of_forall_isCrossing_eq_false (E : RTEvaluation C k p)
    {H : Type} [Finite H] (G : SphericalGraphWithArcs C H) (hG : ∀ h, G.isCrossing h = false) :
    G.eval E = E.eval G.graph G.coloring fun h hs => G.coupon h hs (hG h) := by
  unfold SphericalGraphWithArcs.eval
  congr 1
  funext h hs
  simp only [hG h, Bool.false_eq_true, ↓reduceDIte]

namespace SphericalGraph

theorem apply_eq_of_mem_closure {H ι : Type} (f : H → ι) (s : Set (Equiv.Perm H))
    (hs : ∀ g ∈ s, ∀ x, f (g x) = f x) {g : Equiv.Perm H} (hg : g ∈ Subgroup.closure s) :
    ∀ x, f (g x) = f x := by
  refine Subgroup.closure_induction (p := fun g _ => ∀ x, f (g x) = f x) ?_ ?_ ?_ ?_ hg
  · exact hs
  · intro x; rfl
  · intro g g' _ _ ihg ihg' x; rw [Equiv.Perm.mul_apply, ihg, ihg']
  · intro g _ ih x; rw [← ih (g⁻¹ x)]; exact congrArg f (Equiv.apply_symm_apply g x)

theorem apply_eq_of_mem_zpowers {H ι : Type} (f : H → ι) (σ : Equiv.Perm H)
    (hσ : ∀ x, f (σ x) = f x) {g : Equiv.Perm H} (hg : g ∈ Subgroup.zpowers σ) :
    ∀ x, f (g x) = f x :=
  apply_eq_of_mem_closure f {σ} (fun g hg => by rw [Set.mem_singleton_iff.mp hg]; exact hσ)
    (by rw [← Subgroup.zpowers_eq_closure]; exact hg)

theorem label_eq_of_sameCycle {H ι : Type} (f : H → ι) (ρ : Equiv.Perm H)
    (hρ : ∀ x, f (ρ x) = f x) {s t : H} (h : ρ.SameCycle s t) : f s = f t := by
  obtain ⟨i, rfl⟩ := h
  exact (apply_eq_of_mem_zpowers f ρ hρ (Subgroup.zpow_mem_zpowers ρ i) s).symm

theorem orbitCount_zpowers_eq {H : Type} [Finite H] (σ : Equiv.Perm H) {ι : Type} [Finite ι]
    (f : H → ι) (N : ℕ) (hf : ∀ x, f (σ x) = f x) (hs : ∀ i, ∃ x, f x = i)
    (ht : ∀ x y, f x = f y → ∃ n : Fin N, (σ ^ (n : ℕ)) y = x) :
    orbitCount (Subgroup.zpowers σ) = Nat.card ι := by
  unfold orbitCount
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift f ?_) ⟨?_, ?_⟩)
  · rintro a b ⟨⟨g, hg⟩, e⟩
    exact (congrArg f (show g b = a from e)).symm.trans (apply_eq_of_mem_zpowers f σ hf hg b)
  · intro a b
    induction a using Quotient.inductionOn with | h x => ?_
    induction b using Quotient.inductionOn with | h y => ?_
    intro hxy
    obtain ⟨n, hn⟩ := ht x y hxy
    exact Quotient.sound ⟨⟨σ ^ (n : ℕ), Subgroup.npow_mem_zpowers σ n⟩, hn⟩
  · intro i
    obtain ⟨x, hx⟩ := hs i
    exact ⟨Quotient.mk _ x, hx⟩

def Coloring.ofLabel {D : Type*} {H : Type} [Finite H] (Γ : SphericalGraph H) {ι : Type}
    (f : H → ι) (N : ℕ) (hf : ∀ x, f (Γ.rotation x) = f x)
    (ht : ∀ x y, f x = f y → ∃ n : Fin N, (Γ.rotation ^ (n : ℕ)) y = x)
    (color : H → D) (isStart : H → Bool) (hex : ∀ h, ∃ s, isStart s = true ∧ f s = f h)
    (hu : ∀ s t, isStart s = true → isStart t = true → f s = f t → s = t) : Γ.Coloring D where
  color := color
  isStart := isStart
  exists_start h := by
    obtain ⟨s, hs, e⟩ := hex h
    obtain ⟨n, hn⟩ := ht s h e
    exact ⟨s, hs, ((n : ℕ) : ℤ), by rw [zpow_natCast]; exact hn⟩
  start_unique s t hs ht' hst := hu s t hs ht' (label_eq_of_sameCycle f Γ.rotation hf hst)

def thetaRotation : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 3 4 * Equiv.swap 4 5)

def thetaEdgeInv : Equiv.Perm (Fin 6) := Equiv.swap 0 3 * Equiv.swap 1 5 * Equiv.swap 2 4

def thetaVertex : Fin 6 → Fin 2 := ![0, 0, 0, 1, 1, 1]

def thetaFace : Fin 6 → Fin 3 := ![0, 1, 2, 1, 0, 2]

theorem thetaGraph_euler :
    2 * (orbitCount (Subgroup.zpowers thetaRotation) +
      orbitCount (Subgroup.zpowers (thetaRotation * thetaEdgeInv))) =
    Nat.card (Fin 6) + 4 * orbitCount (Subgroup.closure {thetaEdgeInv, thetaRotation}) := by
  have hV := orbitCount_zpowers_eq thetaRotation thetaVertex 6 (by decide) (by decide) (by decide)
  have hF := orbitCount_zpowers_eq (thetaRotation * thetaEdgeInv) thetaFace 6 (by decide)
    (by decide) (by decide)
  have hK : orbitCount (Subgroup.closure {thetaEdgeInv, thetaRotation}) = 1 := by
    have hα : thetaEdgeInv ∈ Subgroup.closure {thetaEdgeInv, thetaRotation} :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    have hρ : thetaRotation ∈ Subgroup.closure {thetaEdgeInv, thetaRotation} :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    refine orbitCount_eq_one _ 0 fun y => ?_
    fin_cases y
    · exact ⟨1, Subgroup.one_mem _, by decide⟩
    · exact ⟨thetaRotation * thetaRotation, Subgroup.mul_mem _ hρ hρ, by decide⟩
    · exact ⟨thetaRotation, hρ, by decide⟩
    · exact ⟨thetaEdgeInv, hα, by decide⟩
    · exact ⟨thetaEdgeInv * thetaRotation * thetaRotation,
        Subgroup.mul_mem _ (Subgroup.mul_mem _ hα hρ) hρ, by decide⟩
    · exact ⟨thetaEdgeInv * thetaRotation, Subgroup.mul_mem _ hα hρ, by decide⟩
  rw [hV, hF, hK]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]

def thetaGraph : SphericalGraph (Fin 6) where
  edgeInv := thetaEdgeInv
  edgeInv_edgeInv := by decide
  edgeInv_ne := by decide
  rotation := thetaRotation
  isOut h := decide (h.val < 3)
  isOut_edgeInv := by decide
  euler := thetaGraph_euler

theorem thetaGraph_minimalPeriod (h : Fin 6) :
    Function.minimalPeriod thetaGraph.rotation h = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact Function.minimalPeriod_eq_prime (by revert h; decide) (by revert h; decide)

theorem thetaGraph_vertexCount : orbitCount (Subgroup.zpowers thetaGraph.rotation) = 2 := by
  refine (orbitCount_zpowers_eq thetaRotation thetaVertex 6 (by decide) (by decide)
    (by decide)).trans ?_
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]

theorem thetaGraph_faceCount :
    orbitCount (Subgroup.zpowers (thetaGraph.rotation * thetaGraph.edgeInv)) = 3 := by
  refine (orbitCount_zpowers_eq (thetaRotation * thetaEdgeInv) thetaFace 6 (by decide)
    (by decide) (by decide)).trans ?_
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]

def thetaEdgeInvMirror : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5

theorem not_exists_sphericalGraph_thetaMirror : ¬ ∃ Γ : SphericalGraph (Fin 6),
    Γ.edgeInv = thetaEdgeInvMirror ∧ Γ.rotation = thetaRotation := by
  rintro ⟨Γ, hα, hρ⟩
  have hV := orbitCount_zpowers_eq thetaRotation thetaVertex 6 (by decide) (by decide) (by decide)
  have hF := orbitCount_zpowers_eq (thetaRotation * thetaEdgeInvMirror) (fun _ => (0 : Fin 1)) 6
    (by decide) (by decide) (by decide)
  have hK : 0 < orbitCount (Subgroup.closure {Γ.edgeInv, Γ.rotation}) := Nat.card_pos
  have he := Γ.euler
  rw [hα, hρ] at he hK
  rw [hV, hF] at he
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at he
  omega

theorem not_exists_thetaColoring_isStart_false {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [LeftRigidCategory C] :
    ¬ ∃ c : thetaGraph.Coloring C, ∀ h, c.isStart h = false := by
  rintro ⟨c, hc⟩
  obtain ⟨s, hs, -⟩ := c.exists_start 0
  rw [hc s] at hs
  exact Bool.false_ne_true hs

theorem thetaGraph_sameCycle_zero_one : thetaGraph.rotation.SameCycle 0 1 :=
  ⟨1, by decide⟩

theorem not_exists_thetaColoring_isStart_true {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [LeftRigidCategory C] :
    ¬ ∃ c : thetaGraph.Coloring C, ∀ h, c.isStart h = true := by
  rintro ⟨c, hc⟩
  exact absurd (c.start_unique 0 1 (hc 0) (hc 1) thetaGraph_sameCycle_zero_one) (by decide)

theorem not_exists_thetaColoring_isStart_zero_one_three {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [LeftRigidCategory C] :
    ¬ ∃ c : thetaGraph.Coloring C, ∀ h, c.isStart h = decide (h = 0 ∨ h = 1 ∨ h = 3) := by
  rintro ⟨c, hc⟩
  exact absurd (c.start_unique 0 1 ((hc 0).trans (by decide)) ((hc 1).trans (by decide))
    thetaGraph_sameCycle_zero_one) (by decide)

end SphericalGraph

noncomputable section

namespace SphericalGraph

local instance leftRigidVecRat : LeftRigidCategory (FGModuleCat.{0} ℚ) :=
  BraidedCategory.leftRigidCategoryOfRightRigidCategory

abbrev planeRat : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)

def thetaColoring : thetaGraph.Coloring (FGModuleCat.{0} ℚ) :=
  Coloring.ofLabel thetaGraph thetaVertex 6 (by decide) (by decide) (fun _ => planeRat)
    (fun h => decide (h = 0 ∨ h = 3)) (by decide) (by decide)

theorem thetaGraph_signedColors_zero :
    thetaGraph.signedColors thetaColoring.color 0 = [planeRat, planeRat, planeRat] := by
  unfold signedColors
  rw [thetaGraph_minimalPeriod]
  rfl

theorem thetaGraph_signedColors_three :
    thetaGraph.signedColors thetaColoring.color 3 = [(ᘁplaneRat : FGModuleCat.{0} ℚ),
      (ᘁplaneRat : FGModuleCat.{0} ℚ), (ᘁplaneRat : FGModuleCat.{0} ℚ)] := by
  unfold signedColors
  rw [thetaGraph_minimalPeriod]
  rfl

def arcRotation : Equiv.Perm (Fin 8) :=
  Equiv.swap 0 1 * (Equiv.swap 2 3 * Equiv.swap 3 4 * Equiv.swap 4 5) * Equiv.swap 6 7

def arcEdgeInv : Equiv.Perm (Fin 8) :=
  Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 4 6 * Equiv.swap 5 7

def arcVertex : Fin 8 → Fin 3 := ![0, 0, 1, 1, 1, 1, 2, 2]

def arcFace : Fin 8 → Fin 3 := ![0, 1, 1, 0, 1, 2, 2, 1]

def arcIsOut (h : Fin 8) : Bool := decide (h = 0 ∨ h = 1 ∨ h = 4 ∨ h = 5)

def arcIsArc (h : Fin 8) : Bool := decide (h = 1 ∨ h = 3 ∨ h = 5 ∨ h = 7)

def arcIsCrossing (h : Fin 8) : Bool := decide (2 ≤ h.val ∧ h.val ≤ 5)

def arcIsStart (h : Fin 8) : Bool := decide (h = 0 ∨ h = 3 ∨ h = 6)

theorem arcGraph_euler :
    2 * (orbitCount (Subgroup.zpowers arcRotation) +
      orbitCount (Subgroup.zpowers (arcRotation * arcEdgeInv))) =
    Nat.card (Fin 8) + 4 * orbitCount (Subgroup.closure {arcEdgeInv, arcRotation}) := by
  have hV := orbitCount_zpowers_eq arcRotation arcVertex 8 (by decide) (by decide) (by decide)
  have hF := orbitCount_zpowers_eq (arcRotation * arcEdgeInv) arcFace 8 (by decide) (by decide)
    (by decide)
  have hK : orbitCount (Subgroup.closure {arcEdgeInv, arcRotation}) = 1 := by
    have hα : arcEdgeInv ∈ Subgroup.closure {arcEdgeInv, arcRotation} :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    have hρ : arcRotation ∈ Subgroup.closure {arcEdgeInv, arcRotation} :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hρ2 := Subgroup.pow_mem _ hρ 2
    refine orbitCount_eq_one _ 0 fun y => ?_
    fin_cases y
    · exact ⟨1, Subgroup.one_mem _, by decide +kernel⟩
    · exact ⟨arcRotation, hρ, by decide +kernel⟩
    · exact ⟨arcEdgeInv, hα, by decide +kernel⟩
    · exact ⟨arcEdgeInv * arcRotation ^ 3, Subgroup.mul_mem _ hα (Subgroup.pow_mem _ hρ 3),
        by decide +kernel⟩
    · exact ⟨arcEdgeInv * arcRotation ^ 2, Subgroup.mul_mem _ hα hρ2, by decide +kernel⟩
    · exact ⟨arcEdgeInv * arcRotation, Subgroup.mul_mem _ hα hρ, by decide +kernel⟩
    · exact ⟨arcEdgeInv * arcRotation ^ 2 * arcEdgeInv,
        Subgroup.mul_mem _ (Subgroup.mul_mem _ hα hρ2) hα, by decide +kernel⟩
    · exact ⟨arcEdgeInv * arcRotation ^ 2 * arcEdgeInv * arcRotation,
        Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hα hρ2) hα) hρ,
        by decide +kernel⟩
  rw [hV, hF, hK]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]

def arcGraph : SphericalGraph (Fin 8) where
  edgeInv := arcEdgeInv
  edgeInv_edgeInv := by decide
  edgeInv_ne := by decide
  rotation := arcRotation
  isOut := arcIsOut
  isOut_edgeInv := by decide
  euler := arcGraph_euler

def arcCenterColor : Center (FGModuleCat.{0} ℚ) :=
  Center.ofBraidedObj (ᘁplaneRat : FGModuleCat.{0} ℚ)

def arcColorFun (h : Fin 8) : FGModuleCat.{0} ℚ :=
  if arcIsArc h then (ᘁplaneRat : FGModuleCat.{0} ℚ) else planeRat

def arcColoring : arcGraph.Coloring (FGModuleCat.{0} ℚ) :=
  Coloring.ofLabel arcGraph arcVertex 8 (by decide) (by decide) arcColorFun arcIsStart
    (by decide) (by decide)

theorem arcGraph_edgeColor (h : Fin 8) : arcGraph.edgeColor arcColorFun h = arcColorFun h := by
  have hα : arcIsArc (arcGraph.edgeInv h) = arcIsArc h := by revert h; decide
  unfold edgeColor
  rcases Bool.eq_false_or_eq_true (arcGraph.isOut h) with ho | ho <;> rw [ho]
  · rfl
  · show arcColorFun (arcGraph.edgeInv h) = arcColorFun h
    unfold arcColorFun
    rw [hα]

theorem arcGraph_minimalPeriod_three : Function.minimalPeriod arcGraph.rotation 3 = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Function.minimalPeriod_eq_prime_pow (p := 2) (k := 1) (by decide) (by decide)

theorem arcGraph_signedColors_zero :
    arcGraph.signedColors arcColorFun 0 = [planeRat, (ᘁplaneRat : FGModuleCat.{0} ℚ)] := by
  unfold signedColors
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Function.minimalPeriod_eq_prime (p := 2) (f := ⇑arcGraph.rotation) (x := 0)
    (by decide) (by decide)]
  rfl

theorem arcGraph_signedColors_six :
    arcGraph.signedColors arcColorFun 6 = [(ᘁplaneRat : FGModuleCat.{0} ℚ),
      (ᘁ(ᘁplaneRat : FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ)] := by
  unfold signedColors
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Function.minimalPeriod_eq_prime (p := 2) (f := ⇑arcGraph.rotation) (x := 6)
    (by decide) (by decide)]
  rfl

def arcSegment : SphericalGraphWithArcs (FGModuleCat.{0} ℚ) (Fin 8) where
  graph := arcGraph
  coloring := arcColoring
  isArc := arcIsArc
  isArc_edgeInv := by decide
  arcColor _ := arcCenterColor
  arcColor_fst h ha _ := by
    show (ᘁplaneRat : FGModuleCat.{0} ℚ) = arcColorFun h
    simp [arcColorFun, ha]
  isCrossing := arcIsCrossing
  isCrossing_rotation := by decide
  isArc_rotation := by decide
  isOut_through := by decide
  isStart_iff := by decide
  arcColor_through _ _ _ _ := rfl
  edgeColor_through h _ _ := by
    have e : arcIsArc (arcGraph.rotation (arcGraph.rotation h)) = arcIsArc h := by
      revert h; decide
    show arcGraph.edgeColor arcColorFun _ = arcGraph.edgeColor arcColorFun h
    rw [arcGraph_edgeColor, arcGraph_edgeColor]
    unfold arcColorFun
    rw [e]
  signedColors_crossing h hc hs := by
    have h3 : h = 3 := by revert h; decide
    subst h3
    show arcGraph.signedColors arcColorFun 3 = _
    unfold signedColors
    rw [arcGraph_minimalPeriod_three]
    rfl
  strand_ends h := ⟨if arcIsCrossing (arcEdgeInv h) then 1 else 0, by revert h; decide⟩
  coupon h hs hc := by
    refine if h0 : h = 0 then ?_ else ?_
    · subst h0
      exact (η_ (ᘁplaneRat : FGModuleCat.{0} ℚ) planeRat ≫ (β_ _ _).hom) ≫
        eqToHom (congrArg tensorList arcGraph_signedColors_zero).symm
    · have h6 : h = 6 := by revert h; decide
      subst h6
      exact (η_ (ᘁ(ᘁplaneRat : FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ)
          (ᘁplaneRat : FGModuleCat.{0} ℚ) ≫ (β_ _ _).hom) ≫
        eqToHom (congrArg tensorList arcGraph_signedColors_six).symm

theorem arcSegment_isCrossing_three : arcSegment.isCrossing 3 = true := rfl

theorem arcGraph_signedColors_three :
    arcGraph.signedColors arcColorFun 3 = [(ᘁ(ᘁplaneRat : FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ),
      planeRat, (ᘁplaneRat : FGModuleCat.{0} ℚ), (ᘁplaneRat : FGModuleCat.{0} ℚ)] := by
  unfold signedColors
  rw [arcGraph_minimalPeriod_three]
  rfl

namespace ThinPUnit

local instance homAddCommGroup (X Y : Discrete PUnit.{1}) : AddCommGroup (X ⟶ Y) where
  add f _ := f
  add_assoc _ _ _ := Subsingleton.elim _ _
  zero := Discrete.eqToHom (Subsingleton.elim _ _)
  zero_add _ := Subsingleton.elim _ _
  add_zero _ := Subsingleton.elim _ _
  nsmul _ f := f
  nsmul_zero _ := Subsingleton.elim _ _
  nsmul_succ _ _ := Subsingleton.elim _ _
  neg f := f
  zsmul _ f := f
  zsmul_zero' _ := Subsingleton.elim _ _
  zsmul_succ' _ _ := Subsingleton.elim _ _
  zsmul_neg' _ _ := Subsingleton.elim _ _
  neg_add_cancel _ := Subsingleton.elim _ _
  add_comm _ _ := Subsingleton.elim _ _

local instance instPreadditiveDiscretePUnit : Preadditive (Discrete PUnit.{1}) where
  add_comp := by intros; exact Subsingleton.elim _ _
  comp_add := by intros; exact Subsingleton.elim _ _

local instance homModule (X Y : Discrete PUnit.{1}) : Module ℚ (X ⟶ Y) where
  smul _ f := f
  one_smul _ := Subsingleton.elim _ _
  mul_smul _ _ _ := Subsingleton.elim _ _
  smul_zero _ := Subsingleton.elim _ _
  smul_add _ _ _ := Subsingleton.elim _ _
  add_smul _ _ _ := Subsingleton.elim _ _
  zero_smul _ := Subsingleton.elim _ _

local instance instLinearRatDiscretePUnit : Linear ℚ (Discrete PUnit.{1}) where
  smul_comp := by intros; exact Subsingleton.elim _ _
  comp_smul := by intros; exact Subsingleton.elim _ _

local instance instMonoidalPreadditiveDiscretePUnit : MonoidalPreadditive (Discrete PUnit.{1}) where
  whiskerLeft_zero := by intros; exact Subsingleton.elim _ _
  zero_whiskerRight := by intros; exact Subsingleton.elim _ _
  whiskerLeft_add := by intros; exact Subsingleton.elim _ _
  add_whiskerRight := by intros; exact Subsingleton.elim _ _

local instance instMonoidalLinearRatDiscretePUnit : MonoidalLinear ℚ (Discrete PUnit.{1}) where
  whiskerLeft_smul := by intros; exact Subsingleton.elim _ _
  smul_whiskerRight := by intros; exact Subsingleton.elim _ _

local instance thinExactPairing (X Y : Discrete PUnit.{1}) : ExactPairing X Y where
  coevaluation' := Discrete.eqToHom (Subsingleton.elim _ _)
  evaluation' := Discrete.eqToHom (Subsingleton.elim _ _)
  coevaluation_evaluation' := Subsingleton.elim _ _
  evaluation_coevaluation' := Subsingleton.elim _ _

local instance instLeftRigidCategoryDiscretePUnit : LeftRigidCategory (Discrete PUnit.{1}) where
  leftDual _X := ⟨_X⟩

def rtEvaluationThin : RTEvaluation (Discrete PUnit.{1}) ℚ
    (fun X => Discrete.eqToIso (Subsingleton.elim _ _)) where
  eval _ _ _ := 𝟙 _
  eval_empty := by intros; exact Subsingleton.elim _ _
  eval_rotate := by intros; exact Subsingleton.elim _ _
  eval_contract := by intros; exact Subsingleton.elim _ _
  eval_loop := by intros; exact Subsingleton.elim _ _
  eval_flower := by intros; exact Subsingleton.elim _ _
  eval_segment := by intros; exact Subsingleton.elim _ _

end ThinPUnit

end SphericalGraph

end

namespace SphericalGraph.TrivRT

def TrivFusion (_k : Type) : Type := Unit

variable (k : Type) [Field k]

instance : Category (TrivFusion k) where
  Hom _ _ := k
  id _ := (1 : k)
  comp f g := (f * g : k)
  id_comp f := one_mul (M := k) f
  comp_id f := mul_one (M := k) f
  assoc f g h := mul_assoc (G := k) f g h

instance : MonoidalCategory (TrivFusion k) where
  tensorObj _ _ := ()
  whiskerLeft := fun _ {_ _} f => f
  whiskerRight := fun {_ _} f _ => f
  tensorHom := fun {_ _ _ _} f g => (f * g : k)
  tensorUnit := ()
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := mul_one (1 : k)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    show (f₁ * f₂ : k) * (g₁ * g₂) = (f₁ * g₁) * (f₂ * g₂)
    ring
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := by
    show (f₁ * f₂ * f₃ : k) * 1 = 1 * (f₁ * (f₂ * f₃))
    ring
  leftUnitor_naturality f := by
    show (f : k) * 1 = 1 * f
    ring
  rightUnitor_naturality f := by
    show (f : k) * 1 = 1 * f
    ring
  pentagon _ _ _ _ := by
    show (1 : k) * (1 * 1) = 1 * 1
    ring
  triangle _ _ := by
    show (1 : k) * 1 = 1
    ring

instance : Preadditive (TrivFusion k) where
  homGroup _ _ := inferInstanceAs (AddCommGroup k)
  add_comp _ _ _ f f' g := add_mul (R := k) f f' g
  comp_add _ _ _ f g g' := mul_add (R := k) f g g'

instance : Linear k (TrivFusion k) where
  homModule _ _ := inferInstanceAs (Module k k)
  smul_comp _ _ _ r f g := smul_mul_assoc (β := k) r f g
  comp_smul _ _ _ f r g := mul_smul_comm (α := k) r f g

instance : MonoidalPreadditive (TrivFusion k) where
  whiskerLeft_zero := by intros; rfl
  zero_whiskerRight := by intros; rfl
  whiskerLeft_add := by intros; rfl
  add_whiskerRight := by intros; rfl

instance : MonoidalLinear k (TrivFusion k) where
  whiskerLeft_smul := by intros; rfl
  smul_whiskerRight := by intros; rfl

@[reducible] def trivExactPairing (X : TrivFusion k) : ExactPairing X X where
  coevaluation' := (1 : k)
  evaluation' := (1 : k)
  coevaluation_evaluation' := by
    show (1 : k) * (1 * 1) = 1 * 1
    simp only [mul_one]
  evaluation_coevaluation' := by
    show (1 : k) * (1 * 1) = 1 * 1
    simp only [mul_one]

instance : LeftRigidCategory (TrivFusion k) where
  leftDual := fun X => { leftDual := X, exact := trivExactPairing k X }

def trivPivot (X : TrivFusion k) : X ≅ ᘁ(ᘁX : TrivFusion k) := Iso.refl X

section simps

variable {k}

theorem comp_eq {X Y Z : TrivFusion k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = ((f : k) * (g : k) : k) := rfl
theorem id_eq (X : TrivFusion k) : 𝟙 X = (1 : k) := rfl
theorem whiskerLeft_eq (X : TrivFusion k) {Y Z : TrivFusion k} (f : Y ⟶ Z) :
    X ◁ f = (f : k) := rfl
theorem whiskerRight_eq {Y Z : TrivFusion k} (f : Y ⟶ Z) (X : TrivFusion k) :
    f ▷ X = (f : k) := rfl
theorem tensorHom_eq {X Y X' Y' : TrivFusion k} (f : X ⟶ Y) (g : X' ⟶ Y') :
    f ⊗ₘ g = ((f : k) * (g : k) : k) := rfl
theorem associator_hom (X Y Z : TrivFusion k) : (α_ X Y Z).hom = (1 : k) := rfl
theorem associator_inv (X Y Z : TrivFusion k) : (α_ X Y Z).inv = (1 : k) := rfl
theorem leftUnitor_hom (X : TrivFusion k) : (λ_ X).hom = (1 : k) := rfl
theorem leftUnitor_inv (X : TrivFusion k) : (λ_ X).inv = (1 : k) := rfl
theorem rightUnitor_hom (X : TrivFusion k) : (ρ_ X).hom = (1 : k) := rfl
theorem rightUnitor_inv (X : TrivFusion k) : (ρ_ X).inv = (1 : k) := rfl
theorem coev_eq (X : TrivFusion k) : η_ (ᘁX : TrivFusion k) X = (1 : k) := rfl
theorem ev_eq (X : TrivFusion k) : ε_ (ᘁX : TrivFusion k) X = (1 : k) := rfl
theorem pivot_hom (X : TrivFusion k) : (trivPivot k X).hom = (1 : k) := rfl
theorem pivot_inv (X : TrivFusion k) : (trivPivot k X).inv = (1 : k) := rfl
theorem eqToHom_eq {X Y : TrivFusion k} (e : X = Y) : eqToHom e = (1 : k) := by
  cases e; rfl

theorem tensorListAppendIso_hom_inv :
    ∀ l l' : List (TrivFusion k), (tensorListAppendIso l l').hom = (1 : k) ∧
      (tensorListAppendIso l l').inv = (1 : k)
  | [], _ => ⟨rfl, rfl⟩
  | [_], [] => ⟨rfl, rfl⟩
  | [_], _ :: _ => ⟨rfl, rfl⟩
  | a :: b :: l, l' => by
    obtain ⟨h1, h2⟩ := tensorListAppendIso_hom_inv (b :: l) l'
    rw [tensorListAppendIso]
    refine ⟨?_, ?_⟩
    · change ((tensorListAppendIso (b :: l) l').hom : k) * 1 = 1
      rw [h1, mul_one]
    · change (1 : k) * (tensorListAppendIso (b :: l) l').inv = 1
      rw [h2, mul_one]

theorem tensorListAppendIso_hom (l l' : List (TrivFusion k)) :
    (tensorListAppendIso l l').hom = (1 : k) := (tensorListAppendIso_hom_inv l l').1
theorem tensorListAppendIso_inv (l l' : List (TrivFusion k)) :
    (tensorListAppendIso l l').inv = (1 : k) := (tensorListAppendIso_hom_inv l l').2

omit [Field k] in
theorem list_eq_of_length {l l' : List (TrivFusion k)} (h : l.length = l'.length) : l = l' := by
  induction l generalizing l' with
  | nil => exact (List.length_eq_zero_iff.mp h.symm).symm
  | cons x l ih =>
    cases l' with
    | nil => exact absurd h (by simp)
    | cons y l' => exact congrArg₂ List.cons rfl (ih (by simpa using h))

theorem finprod_split {α : Type} [Finite α] (f : α → k) (S : Set α) :
    ∏ᶠ x, f x = (∏ᶠ x ∈ S, f x) * ∏ᶠ x ∈ Sᶜ, f x := by
  rw [← finprod_mem_univ, ← Set.union_compl_self S,
    finprod_mem_union disjoint_compl_right (Set.toFinite _) (Set.toFinite _)]

theorem finprod_mem_of_support {α : Type} [Finite α] (f : α → k) (S t : Set α) (ht : t ⊆ S)
    (h : ∀ x ∈ S, x ∉ t → f x = 1) : ∏ᶠ x ∈ S, f x = ∏ᶠ x ∈ t, f x := by
  have h1 : ∏ᶠ x ∈ S \ t, f x = 1 :=
    finprod_mem_eq_one_of_forall_eq_one fun x hx => h x hx.1 hx.2
  rw [← Set.union_sdiff_cancel ht,
    finprod_mem_union Set.disjoint_sdiff_right (Set.toFinite _) (Set.toFinite _), h1, mul_one]

end simps

theorem perm_sameCycle_pow {H : Type} (σ : Equiv.Perm H) (x : H) (n : ℕ) :
    σ.SameCycle x ((σ ^ n) x) :=
  ⟨n, by rw [zpow_natCast]⟩

theorem cycle_induction {H : Type} [Finite H] (σ : Equiv.Perm H) (a : H) (P : H → Prop) (h0 : P a)
    (hstep : ∀ y, P y → P (σ y)) (x : H) (hx : σ.SameCycle x a) : P x := by
  obtain ⟨n, hn⟩ := hx.symm.exists_nat_pow_eq
  subst hn
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hstep _ (ih (perm_sameCycle_pow σ a n).symm)

theorem legCap_eq (X : TrivFusion k) (b : Bool) : legCap (trivPivot k) X b = (1 : k) := by
  cases b
  · change (1 : k) * 1 = 1
    exact mul_one 1
  · rfl

section graph

variable {H : Type} [Finite H] (Γ : SphericalGraph H)

theorem skip_of_ne (a x : H) (h1 : Γ.rotation x ≠ a) (h2 : Γ.rotation x ≠ Γ.edgeInv a) :
    Γ.skip a x = Γ.rotation x := by
  unfold SphericalGraph.skip
  rw [if_neg h1, if_neg h2]

theorem sameCycle_pow (x : H) (n : ℕ) : Γ.rotation.SameCycle x ((Γ.rotation ^ n) x) :=
  ⟨n, by rw [zpow_natCast]⟩

def vertexPair (a : H) : Set H :=
  {h | Γ.rotation.SameCycle h a ∨ Γ.rotation.SameCycle h (Γ.edgeInv a)}

variable {H' : Type} [Finite H'] (Γ' : SphericalGraph H') (i : H' → H) (a : H)

theorem minimalPeriod_eq_of_removal (hi : Function.Injective i)
    (hrot : ∀ h, i (Γ'.rotation h) = Γ.skip a (i h)) (h : H')
    (ha : ¬ Γ.rotation.SameCycle (i h) a) (hb : ¬ Γ.rotation.SameCycle (i h) (Γ.edgeInv a)) :
    Function.minimalPeriod Γ'.rotation h = Function.minimalPeriod Γ.rotation (i h) := by
  have key : ∀ n : ℕ, i ((Γ'.rotation ^ n) h) = (Γ.rotation ^ n) (i h) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hc := sameCycle_pow Γ (i h) (n + 1)
      rw [pow_succ', Equiv.Perm.mul_apply] at hc
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hrot, ih]
      apply skip_of_ne
      · intro e
        exact ha (e ▸ hc)
      · intro e
        exact hb (e ▸ hc)
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow]
  rw [← key n]
  exact hi.eq_iff.symm

theorem merge (hi : Function.Injective i) (hrange : Set.range i = {a, Γ.edgeInv a}ᶜ)
    (hrot : ∀ h, i (Γ'.rotation h) = Γ.skip a (i h)) (s' : H') (z : H)
    (hz : z = a ∨ z = Γ.edgeInv a)
    (hpred : ∀ x, x ≠ a → x ≠ Γ.edgeInv a → Γ.rotation x = z →
      ∃ g, i g = Γ.skip a x ∧ Γ'.rotation.SameCycle g s')
    (hnot : ∀ x, Γ.rotation.SameCycle x z → x ≠ a → x ≠ Γ.edgeInv a → Γ.rotation x ≠ z →
      Γ.rotation x ≠ a ∧ Γ.rotation x ≠ Γ.edgeInv a) :
    ∀ h', Γ.rotation.SameCycle (i h') z → Γ'.rotation.SameCycle h' s' := by
  have hx : ∀ h', i h' ≠ a ∧ i h' ≠ Γ.edgeInv a := by
    intro h'
    have : i h' ∈ Set.range i := ⟨h', rfl⟩
    rw [hrange] at this
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this
    exact this
  intro h' hc
  obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
  induction n generalizing h' with
  | zero =>
    rw [pow_zero, Equiv.Perm.one_apply] at hn
    rcases hz with rfl | rfl
    · exact absurd hn (hx h').1
    · exact absurd hn (hx h').2
  | succ n ih =>
    rw [pow_succ, Equiv.Perm.mul_apply] at hn
    by_cases hr : Γ.rotation (i h') = z
    · obtain ⟨g, hg, hgs⟩ := hpred (i h') (hx h').1 (hx h').2 hr
      rw [← hrot] at hg
      rw [hi hg] at hgs
      exact Equiv.Perm.sameCycle_apply_left.mp hgs
    · obtain ⟨n1, n2⟩ := hnot (i h') hc (hx h').1 (hx h').2 hr
      have e : i (Γ'.rotation h') = Γ.rotation (i h') :=
        (hrot h').trans (skip_of_ne Γ a _ n1 n2)
      refine Equiv.Perm.sameCycle_apply_left.mp (ih (Γ'.rotation h') ?_ ?_)
      · rw [e]
        exact Equiv.Perm.sameCycle_apply_left.mpr hc
      · rw [e]
        exact hn

end graph

section eval

variable {k}

theorem length_signedColors {H : Type} [Finite H] (Γ : SphericalGraph H)
    (color : H → TrivFusion k) (h : H) :
    (Γ.signedColors color h).length = Function.minimalPeriod Γ.rotation h := by
  simp only [SphericalGraph.signedColors, List.length_map, List.length_range]

variable (k) in
def couponValue {H : Type} [Finite H] (Γ : SphericalGraph H) (c : Γ.Coloring (TrivFusion k))
    (φ : Γ.Coupons c) (h : H) : k :=
  if hs : c.isStart h = true then (φ h hs : k) else 1

theorem couponValue_of_isStart {H : Type} [Finite H] {Γ : SphericalGraph H}
    {c : Γ.Coloring (TrivFusion k)} (φ : Γ.Coupons c) {h : H} (hs : c.isStart h = true) :
    couponValue k Γ c φ h = φ h hs := dif_pos hs

theorem couponValue_of_unique {H : Type} [Finite H] {Γ : SphericalGraph H}
    {c : Γ.Coloring (TrivFusion k)} (φ : Γ.Coupons c) {s x : H} (hs : c.isStart s = true)
    (hx : Γ.rotation.SameCycle x s) (hne : x ≠ s) : couponValue k Γ c φ x = 1 :=
  dif_neg fun hx' => hne (c.start_unique x s hx' hs hx)

theorem rest_eq {H : Type} [Finite H] (Γ : SphericalGraph H) {H' : Type} [Finite H']
    (Γ' : SphericalGraph H') (i : H' → H) (a : H) {c : Γ.Coloring (TrivFusion k)}
    {c' : Γ'.Coloring (TrivFusion k)} (φ : Γ.Coupons c) (φ' : Γ'.Coupons c')
    (hR : Γ.IsEdgeRemoval Γ' i a φ φ') :
    ∏ᶠ h' ∈ (i ⁻¹' vertexPair Γ a)ᶜ, couponValue k Γ' c' φ' h' =
      ∏ᶠ h ∈ (vertexPair Γ a)ᶜ, couponValue k Γ c φ h := by
  obtain ⟨hi, hrange, -, hR⟩ := hR
  have himg : i '' (i ⁻¹' vertexPair Γ a)ᶜ = (vertexPair Γ a)ᶜ := by
    rw [← Set.preimage_compl, Set.image_preimage_eq_inter_range, hrange]
    apply Set.inter_eq_left.mpr
    intro x hx hx2
    rcases hx2 with rfl | rfl
    · exact hx (Or.inl (Equiv.Perm.SameCycle.refl _ _))
    · exact hx (Or.inr (Equiv.Perm.SameCycle.refl _ _))
  rw [← himg, finprod_mem_image hi.injOn]
  apply finprod_mem_congr rfl
  intro h' hh'
  simp only [Set.mem_compl_iff, Set.mem_preimage, vertexPair, Set.mem_ofPred_eq, not_or] at hh'
  obtain ⟨hst, hφ⟩ := (hR h').2.2.2 hh'.1 hh'.2
  have hper := minimalPeriod_eq_of_removal Γ Γ' i a hi (fun h => (hR h).2.2.1) h' hh'.1 hh'.2
  have e : Γ'.signedColors c'.color h' = Γ.signedColors c.color (i h') :=
    list_eq_of_length (by rw [length_signedColors, length_signedColors, hper])
  by_cases hs : c.isStart (i h') = true
  · rw [couponValue_of_isStart φ' (hst.trans hs), couponValue_of_isStart φ hs,
      ← hφ (hst.trans hs) hs e, comp_eq, eqToHom_eq, mul_one]
  · unfold couponValue
    rw [dif_neg hs, dif_neg (hst ▸ hs)]

end eval

section laws

variable {H : Type} [Finite H] (Γ : SphericalGraph H) {H' : Type} [Finite H']
  (Γ' : SphericalGraph H') (i : H' → H) (a : H)

omit [Finite H'] in
theorem mem_range_iff (hrange : Set.range i = {a, Γ.edgeInv a}ᶜ) (x : H) :
    x ∈ Set.range i ↔ x ≠ a ∧ x ≠ Γ.edgeInv a := by
  rw [hrange]
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]

open scoped Classical in
theorem merge_contract (hi : Function.Injective i) (hrange : Set.range i = {a, Γ.edgeInv a}ᶜ)
    (hrot : ∀ h, i (Γ'.rotation h) = Γ.skip a (i h)) (s' : H')
    (hnc : ¬ Γ.rotation.SameCycle a (Γ.edgeInv a))
    (hs' : i s' = if Γ.rotation a = a then Γ.rotation (Γ.edgeInv a) else Γ.rotation a) (h' : H')
    (hh : i h' ∈ vertexPair Γ a) : Γ'.rotation.SameCycle h' s' := by
  have hne : Γ.edgeInv a ≠ a := Γ.edgeInv_ne a
  have hB : ∀ g, Γ.rotation.SameCycle (i g) (Γ.edgeInv a) → Γ'.rotation.SameCycle g s' := by
    refine merge Γ Γ' i a hi hrange hrot s' _ (Or.inr rfl) ?_ ?_
    · intro x _ _ hx
      refine ⟨s', ?_, Equiv.Perm.SameCycle.refl _ _⟩
      unfold SphericalGraph.skip
      rw [if_neg (hx ▸ hne), if_pos hx, hs']
    · intro x hx _ _ hr
      refine ⟨fun e => hnc ?_, hr⟩
      have := Equiv.Perm.sameCycle_apply_left.mpr hx
      rw [e] at this
      exact this
  have hA : ∀ g, Γ.rotation.SameCycle (i g) a → Γ'.rotation.SameCycle g s' := by
    refine merge Γ Γ' i a hi hrange hrot s' _ (Or.inl rfl) ?_ ?_
    · intro x hxa _ hx
      have hskip : Γ.skip a x = if Γ.rotation (Γ.edgeInv a) = Γ.edgeInv a then Γ.rotation a
          else Γ.rotation (Γ.edgeInv a) := by
        unfold SphericalGraph.skip
        rw [if_pos hx]
      by_cases hb : Γ.rotation (Γ.edgeInv a) = Γ.edgeInv a
      · refine ⟨s', ?_, Equiv.Perm.SameCycle.refl _ _⟩
        have hra : Γ.rotation a ≠ a := fun e => hxa (Γ.rotation.injective (hx.trans e.symm))
        rw [hskip, if_pos hb, hs', if_neg hra]
      · have h1 : Γ.rotation (Γ.edgeInv a) ≠ a := fun e =>
          hnc (by
            have := Equiv.Perm.sameCycle_apply_right.mpr
              (Equiv.Perm.SameCycle.refl Γ.rotation (Γ.edgeInv a))
            rw [e] at this
            exact this.symm)
        obtain ⟨g, hg⟩ := (mem_range_iff Γ i a hrange _).mpr ⟨h1, hb⟩
        refine ⟨g, by rw [hg, hskip, if_neg hb], hB g ?_⟩
        rw [hg]
        exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
    · intro x hx _ _ hr
      refine ⟨hr, fun e => hnc ?_⟩
      have := Equiv.Perm.sameCycle_apply_left.mpr hx
      rw [e] at this
      exact this.symm
  rcases hh with h | h
  · exact hA h' h
  · exact hB h' h

theorem merge_loop (hi : Function.Injective i) (hrange : Set.range i = {a, Γ.edgeInv a}ᶜ)
    (hrot : ∀ h, i (Γ'.rotation h) = Γ.skip a (i h)) (s' : H')
    (hra : Γ.rotation a = Γ.edgeInv a) (hs' : i s' = Γ.rotation (Γ.edgeInv a)) (h' : H')
    (hh : i h' ∈ vertexPair Γ a) : Γ'.rotation.SameCycle h' s' := by
  have hne : Γ.edgeInv a ≠ a := Γ.edgeInv_ne a
  have hab : Γ.rotation.SameCycle (Γ.edgeInv a) a := by
    rw [← hra]
    exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
  have hA : ∀ g, Γ.rotation.SameCycle (i g) a → Γ'.rotation.SameCycle g s' := by
    refine merge Γ Γ' i a hi hrange hrot s' _ (Or.inl rfl) ?_ ?_
    · intro x _ _ hx
      refine ⟨s', ?_, Equiv.Perm.SameCycle.refl _ _⟩
      have hb : Γ.rotation (Γ.edgeInv a) ≠ Γ.edgeInv a := fun e =>
        hne (Γ.rotation.injective (e.trans hra.symm))
      unfold SphericalGraph.skip
      rw [if_pos hx, if_neg hb, hs']
    · intro x _ hxa _ hr
      exact ⟨hr, fun e => hxa (Γ.rotation.injective (e.trans hra.symm))⟩
  rcases hh with h | h
  · exact hA h' h
  · exact hA h' (h.trans hab)

end laws

attribute [local simp] comp_eq id_eq whiskerLeft_eq whiskerRight_eq tensorHom_eq associator_hom
  associator_inv leftUnitor_hom leftUnitor_inv rightUnitor_hom rightUnitor_inv coev_eq ev_eq
  pivot_hom pivot_inv eqToHom_eq tensorListAppendIso_hom tensorListAppendIso_inv legCap_eq

noncomputable def trivRTEvaluation : RTEvaluation (TrivFusion k) k (trivPivot k) where
  eval Γ c φ := ∏ᶠ h, couponValue k Γ c φ h
  eval_empty Γ c φ := finprod_of_isEmpty _
  eval_rotate := by
    intro H _ Γ c c' φ φ' s l B hs hs' e e' hcol hoff hrot
    let S : Set H := {h | Γ.rotation.SameCycle h s}
    have hsS : Γ.rotation.SameCycle (Γ.rotation.symm s) s :=
      Equiv.Perm.sameCycle_symm_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
    rw [finprod_split _ S, finprod_split (couponValue k Γ c φ) S]
    congr 1
    · rw [finprod_mem_of_support _ S {Γ.rotation.symm s} (Set.singleton_subset_iff.mpr hsS) ?_,
        finprod_mem_of_support _ S {s}
          (Set.singleton_subset_iff.mpr (Equiv.Perm.SameCycle.refl _ _)) ?_,
        finprod_mem_singleton, finprod_mem_singleton, couponValue_of_isStart φ' hs',
        couponValue_of_isStart φ hs]
      · simpa [rotateMultiplicity] using hrot
      · intro x hx hxt
        exact couponValue_of_unique φ hs hx hxt
      · intro x hx hxt
        exact couponValue_of_unique φ' hs' (Equiv.Perm.SameCycle.trans hx hsS.symm) hxt
    · apply finprod_mem_congr rfl
      intro x hx
      obtain ⟨hst, hφ⟩ := hoff x hx
      have e : Γ.signedColors c'.color x = Γ.signedColors c.color x := by rw [hcol]
      by_cases hsx : c.isStart x = true
      · rw [couponValue_of_isStart φ' (hst.trans hsx), couponValue_of_isStart φ hsx,
          ← hφ (hst.trans hsx) hsx e, comp_eq, eqToHom_eq, mul_one]
      · unfold couponValue
        rw [dif_neg hsx, dif_neg (hst ▸ hsx)]
  eval_contract := by
    intro H H' _ _ Γ Γ' i a c c' φ φ' s' V W X hu hv hs' eu ev e' hR _ hnc hs'eq hφ
    obtain ⟨hi, hrange, -, hR2⟩ := id hR
    have hra : Γ.rotation.SameCycle (Γ.rotation a) a :=
      Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
    have hmem : Γ.rotation a ∈ vertexPair Γ a := Or.inl hra
    have hbm : Γ.edgeInv a ∈ vertexPair Γ a := Or.inr (Equiv.Perm.SameCycle.refl _ _)
    have hdist : Γ.rotation a ≠ Γ.edgeInv a := fun e => hnc (e ▸ hra).symm
    have hs'S : s' ∈ i ⁻¹' vertexPair Γ a := by
      show i s' ∈ vertexPair Γ a
      rw [hs'eq]
      split_ifs
      · exact Or.inr (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))
      · exact hmem
    rw [finprod_split _ (i ⁻¹' vertexPair Γ a),
      finprod_split (couponValue k Γ c φ) (vertexPair Γ a),
      rest_eq Γ Γ' i a φ φ' hR]
    congr 1
    rw [finprod_mem_of_support _ _ {s'} (Set.singleton_subset_iff.mpr hs'S) ?_,
      finprod_mem_singleton,
      finprod_mem_of_support _ _ {Γ.rotation a, Γ.edgeInv a}
        (Set.insert_subset_iff.mpr ⟨hmem, Set.singleton_subset_iff.mpr hbm⟩) ?_,
      finprod_mem_pair hdist, couponValue_of_isStart φ' hs', couponValue_of_isStart φ hu,
      couponValue_of_isStart φ hv]
    · simpa [compositionMap] using hφ
    · intro x hx hxt
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxt
      rcases hx with hx | hx
      · exact couponValue_of_unique φ hu (hx.trans hra.symm) hxt.1
      · exact couponValue_of_unique φ hv hx hxt.2
    · intro x hx hxt
      exact couponValue_of_unique φ' hs' (merge_contract Γ Γ' i a hi hrange
        (fun h => (hR2 h).2.2.1) s' hnc hs'eq x hx) hxt
  eval_loop := by
    intro H H' _ _ Γ Γ' i a c c' φ φ' s' V hs hs' e e' hR hra _ hs'eq hφ
    obtain ⟨hi, hrange, -, hR2⟩ := id hR
    have hab : Γ.rotation.SameCycle (Γ.edgeInv a) a := by
      rw [← hra]
      exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
    have htb : Γ.rotation.SameCycle (Γ.rotation (Γ.edgeInv a)) (Γ.edgeInv a) :=
      Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
    have ht : Γ.rotation (Γ.edgeInv a) ∈ vertexPair Γ a := Or.inr htb
    have hs'S : s' ∈ i ⁻¹' vertexPair Γ a := by
      show i s' ∈ vertexPair Γ a
      rw [hs'eq]
      exact ht
    rw [finprod_split _ (i ⁻¹' vertexPair Γ a),
      finprod_split (couponValue k Γ c φ) (vertexPair Γ a),
      rest_eq Γ Γ' i a φ φ' hR]
    congr 1
    rw [finprod_mem_of_support _ _ {s'} (Set.singleton_subset_iff.mpr hs'S) ?_,
      finprod_mem_singleton,
      finprod_mem_of_support _ _ {Γ.rotation (Γ.edgeInv a)} (Set.singleton_subset_iff.mpr ht) ?_,
      finprod_mem_singleton, couponValue_of_isStart φ' hs', couponValue_of_isStart φ hs]
    · simpa using hφ
    · intro x hx hxt
      have hxa : Γ.rotation.SameCycle x a := hx.elim id fun h => h.trans hab
      exact couponValue_of_unique φ hs (hxa.trans (htb.trans hab).symm) hxt
    · intro x hx hxt
      exact couponValue_of_unique φ' hs' (merge_loop Γ Γ' i a hi hrange
        (fun h => (hR2 h).2.2.1) s' hra hs'eq x hx) hxt
  eval_flower := by
    intro H H' _ _ Γ Γ' i a c c' φ φ' hs e hR hra hrb
    obtain ⟨hi, hrange, -, -⟩ := id hR
    have hab : Γ.rotation.SameCycle (Γ.edgeInv a) a := by
      rw [← hra]
      exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
    have hcyc : ∀ x, Γ.rotation.SameCycle x a → x = a ∨ x = Γ.edgeInv a :=
      cycle_induction Γ.rotation a _ (Or.inl rfl) fun y hy =>
        hy.elim (fun h => Or.inr (h ▸ hra)) (fun h => Or.inl (h ▸ hrb))
    rw [finprod_split (couponValue k Γ c φ) (vertexPair Γ a),
      finprod_split (couponValue k Γ' c' φ') (i ⁻¹' vertexPair Γ a),
      rest_eq Γ Γ' i a φ φ' hR,
      finprod_mem_eq_one_of_forall_eq_one (f := couponValue k Γ' c' φ')
        (s := i ⁻¹' vertexPair Γ a) ?_, one_mul,
      finprod_mem_of_support _ _ {a}
        (Set.singleton_subset_iff.mpr (Or.inl (Equiv.Perm.SameCycle.refl _ _))) ?_,
      finprod_mem_singleton, couponValue_of_isStart φ hs]
    · simp only [comp_eq, eqToHom_eq, legCap_eq, mul_one]
    · intro x hx hxt
      exact couponValue_of_unique φ hs (hx.elim id fun h => h.trans hab) hxt
    · intro x hx
      exfalso
      have hr := (mem_range_iff Γ i a hrange _).mp ⟨x, rfl⟩
      rcases hcyc _ (hx.elim id fun h => h.trans hab) with h | h
      · exact hr.1 h
      · exact hr.2 h
  eval_segment := by
    intro H H' _ _ Γ Γ' i a c c' φ φ' X hu hv eu ev hR _ hra hrb
    obtain ⟨hi, hrange, -, -⟩ := id hR
    have hne : a ≠ Γ.edgeInv a := (Γ.edgeInv_ne a).symm
    have hcyc : ∀ x, x ∈ vertexPair Γ a → x = a ∨ x = Γ.edgeInv a := by
      intro x hx
      rcases hx with hx | hx
      · exact Or.inl (cycle_induction Γ.rotation a (· = a) rfl
          (fun y hy => by rw [hy]; exact hra) x hx)
      · exact Or.inr (cycle_induction Γ.rotation _ (· = Γ.edgeInv a) rfl
          (fun y hy => by rw [hy]; exact hrb) x hx)
    rw [finprod_split (couponValue k Γ c φ) (vertexPair Γ a),
      finprod_split (couponValue k Γ' c' φ') (i ⁻¹' vertexPair Γ a),
      rest_eq Γ Γ' i a φ φ' hR,
      finprod_mem_eq_one_of_forall_eq_one (f := couponValue k Γ' c' φ')
        (s := i ⁻¹' vertexPair Γ a) ?_, one_mul,
      finprod_mem_of_support _ _ {a, Γ.edgeInv a}
        (Set.insert_subset_iff.mpr ⟨Or.inl (Equiv.Perm.SameCycle.refl _ _),
          Set.singleton_subset_iff.mpr (Or.inr (Equiv.Perm.SameCycle.refl _ _))⟩) ?_,
      finprod_mem_pair hne, couponValue_of_isStart φ hu, couponValue_of_isStart φ hv]
    · simp only [compositionMap, LinearMap.mk₂_apply, comp_eq, tensorHom_eq, whiskerLeft_eq,
        whiskerRight_eq, associator_hom, associator_inv, leftUnitor_hom, leftUnitor_inv, ev_eq,
        eqToHom_eq, tensorListAppendIso_hom, tensorListAppendIso_inv, mul_one, one_mul]
    · intro x hx hxt
      exfalso
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxt
      rcases hcyc _ hx with h | h
      · exact hxt.1 h
      · exact hxt.2 h
    · intro x hx
      exfalso
      have hr := (mem_range_iff Γ i a hrange _).mp ⟨x, rfl⟩
      rcases hcyc _ hx with h | h
      · exact hr.1 h
      · exact hr.2 h

noncomputable def rtEvaluationRat_prepWitness : RTEvaluation (TrivFusion ℚ) ℚ (trivPivot ℚ) :=
  trivRTEvaluation ℚ

theorem rtEvaluationRat_prepWitness_flower :
    rtEvaluationRat_prepWitness.eval flowerGraph (flowerColoring (() : TrivFusion ℚ))
      (fun _ _ => (2 : ℚ)) = (2 : ℚ) := by
  show ∏ᶠ h, couponValue ℚ flowerGraph (flowerColoring (() : TrivFusion ℚ)) _ h = 2
  rw [finprod_eq_prod_of_fintype, Fintype.prod_bool]
  show (2 : ℚ) * 1 = 2
  exact mul_one 2

end SphericalGraph.TrivRT

namespace SphericalGraph.VecGRT

open SkeletalVecG TrivRT
open scoped SkeletalVecG

variable {G : Type} [AddCommGroup G] {k : Type} [Field k]

def scalar (x : k) : 𝟙_ (SkVec G k) ⟶ 𝟙_ (SkVec G k) := mk' x fun h => absurd rfl h

theorem val_scalar (x : k) : val (scalar (G := G) x) = x := rfl

theorem val_tensorListAppendIso : ∀ l l' : List (SkVec G k),
    val (tensorListAppendIso l l').hom = 1 ∧ val (tensorListAppendIso l l').inv = 1
  | [], _ => ⟨rfl, rfl⟩
  | [_], [] => ⟨rfl, rfl⟩
  | [_], _ :: _ => ⟨rfl, rfl⟩
  | a :: b :: l, l' => by
    obtain ⟨h1, h2⟩ := val_tensorListAppendIso (b :: l) l'
    rw [tensorListAppendIso]
    refine ⟨?_, ?_⟩
    · change val (tensorListAppendIso (b :: l) l').hom * 1 = 1
      rw [h1, mul_one]
    · change 1 * val (tensorListAppendIso (b :: l) l').inv = 1
      rw [h2, mul_one]

theorem val_tensorListAppendIso_hom (l l' : List (SkVec G k)) :
    val (tensorListAppendIso l l').hom = 1 := (val_tensorListAppendIso l l').1

theorem val_tensorListAppendIso_inv (l l' : List (SkVec G k)) :
    val (tensorListAppendIso l l').inv = 1 := (val_tensorListAppendIso l l').2

theorem val_legCap (X : SkVec G k) (b : Bool) : val (legCap pivot X b) = 1 := by
  cases b
  · exact mul_one (1 : k)
  · rfl

theorem val_compositionMap (V W : List (SkVec G k)) (X : SkVec G k)
    (φ : MultiplicitySpace (V ++ [X])) (ψ : MultiplicitySpace ((ᘁX : SkVec G k) :: W)) :
    val (compositionMap k V W X φ ψ) = val φ * val (tensorListAppendIso V [X]).hom *
      (val ψ * val (tensorListAppendIso [(ᘁX : SkVec G k)] W).hom) *
        val (tensorListAppendIso V W).inv := by
  show 1 * (val φ * val (tensorListAppendIso V [X]).hom *
      (val ψ * val (tensorListAppendIso [(ᘁX : SkVec G k)] W).hom) *
        (1 * (1 * (1 * (1 * val (tensorListAppendIso V W).inv))))) = _
  ring

theorem val_compositionMap_eq (V W : List (SkVec G k)) (X : SkVec G k)
    (φ : MultiplicitySpace (V ++ [X])) (ψ : MultiplicitySpace ((ᘁX : SkVec G k) :: W)) :
    val (compositionMap k V W X φ ψ) = val φ * val ψ := by
  rw [val_compositionMap, val_tensorListAppendIso_hom, val_tensorListAppendIso_hom,
    val_tensorListAppendIso_inv, mul_one, mul_one, mul_one]

attribute [local simp] val_comp val_id val_whiskerLeft val_whiskerRight val_tensorHom
  val_associator_hom val_associator_inv val_leftUnitor_hom val_leftUnitor_inv val_rightUnitor_hom
  val_rightUnitor_inv val_coevaluation val_evaluation val_pivot_hom val_pivot_inv val_eqToHom
  val_tensorListAppendIso_hom val_tensorListAppendIso_inv val_legCap val_scalar

variable (k) in
noncomputable def couponValue {H : Type} [Finite H] (Γ : SphericalGraph H)
    (c : Γ.Coloring (SkVec G k))
    (φ : Γ.Coupons c) (h : H) : k :=
  if hs : c.isStart h = true then val (φ h hs) else 1

theorem couponValue_of_isStart {H : Type} [Finite H] {Γ : SphericalGraph H}
    {c : Γ.Coloring (SkVec G k)} (φ : Γ.Coupons c) {h : H} (hs : c.isStart h = true) :
    couponValue k Γ c φ h = val (φ h hs) := dif_pos hs

theorem couponValue_of_unique {H : Type} [Finite H] {Γ : SphericalGraph H}
    {c : Γ.Coloring (SkVec G k)} (φ : Γ.Coupons c) {s x : H} (hs : c.isStart s = true)
    (hx : Γ.rotation.SameCycle x s) (hne : x ≠ s) : couponValue k Γ c φ x = 1 :=
  dif_neg fun hx' => hne (c.start_unique x s hx' hs hx)

theorem rotation_pow_of_removal {H : Type} [Finite H] (Γ : SphericalGraph H) {H' : Type}
    [Finite H'] (Γ' : SphericalGraph H') (i : H' → H) (a : H)
    (hrot : ∀ h, i (Γ'.rotation h) = Γ.skip a (i h)) (h : H')
    (ha : ¬ Γ.rotation.SameCycle (i h) a) (hb : ¬ Γ.rotation.SameCycle (i h) (Γ.edgeInv a))
    (n : ℕ) : i ((Γ'.rotation ^ n) h) = (Γ.rotation ^ n) (i h) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hc := sameCycle_pow Γ (i h) (n + 1)
    rw [pow_succ', Equiv.Perm.mul_apply] at hc
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hrot, ih]
    apply skip_of_ne
    · intro e
      exact ha (e ▸ hc)
    · intro e
      exact hb (e ▸ hc)

theorem signedColors_of_removal {H : Type} [Finite H] (Γ : SphericalGraph H) {H' : Type}
    [Finite H'] (Γ' : SphericalGraph H') (i : H' → H) (a : H) {c : Γ.Coloring (SkVec G k)}
    {c' : Γ'.Coloring (SkVec G k)} (φ : Γ.Coupons c) (φ' : Γ'.Coupons c')
    (hR : Γ.IsEdgeRemoval Γ' i a φ φ') (h : H')
    (ha : ¬ Γ.rotation.SameCycle (i h) a) (hb : ¬ Γ.rotation.SameCycle (i h) (Γ.edgeInv a)) :
    Γ'.signedColors c'.color h = Γ.signedColors c.color (i h) := by
  obtain ⟨hi, -, hcol, hR⟩ := hR
  have hrot : ∀ h, i (Γ'.rotation h) = Γ.skip a (i h) := fun h => (hR h).2.2.1
  have hedge : ∀ x, Γ'.edgeColor c'.color x = Γ.edgeColor c.color (i x) := by
    intro x
    simp only [edgeColor, hcol, Function.comp_apply, (hR x).1, (hR x).2.1]
  unfold signedColors
  rw [minimalPeriod_eq_of_removal Γ Γ' i a hi hrot h ha hb]
  refine List.map_congr_left fun n _ => ?_
  rw [hedge, (hR _).2.1, rotation_pow_of_removal Γ Γ' i a hrot h ha hb n]

theorem rest_eq {H : Type} [Finite H] (Γ : SphericalGraph H) {H' : Type} [Finite H']
    (Γ' : SphericalGraph H') (i : H' → H) (a : H) {c : Γ.Coloring (SkVec G k)}
    {c' : Γ'.Coloring (SkVec G k)} (φ : Γ.Coupons c) (φ' : Γ'.Coupons c')
    (hR : Γ.IsEdgeRemoval Γ' i a φ φ') :
    ∏ᶠ h' ∈ (i ⁻¹' vertexPair Γ a)ᶜ, couponValue k Γ' c' φ' h' =
      ∏ᶠ h ∈ (vertexPair Γ a)ᶜ, couponValue k Γ c φ h := by
  have hR0 := hR
  obtain ⟨hi, hrange, -, hR⟩ := hR
  have himg : i '' (i ⁻¹' vertexPair Γ a)ᶜ = (vertexPair Γ a)ᶜ := by
    rw [← Set.preimage_compl, Set.image_preimage_eq_inter_range, hrange]
    apply Set.inter_eq_left.mpr
    intro x hx hx2
    rcases hx2 with rfl | rfl
    · exact hx (Or.inl (Equiv.Perm.SameCycle.refl _ _))
    · exact hx (Or.inr (Equiv.Perm.SameCycle.refl _ _))
  rw [← himg, finprod_mem_image hi.injOn]
  apply finprod_mem_congr rfl
  intro h' hh'
  simp only [Set.mem_compl_iff, Set.mem_preimage, vertexPair, Set.mem_ofPred_eq, not_or] at hh'
  obtain ⟨hst, hφ⟩ := (hR h').2.2.2 hh'.1 hh'.2
  have e := signedColors_of_removal Γ Γ' i a φ φ' hR0 h' hh'.1 hh'.2
  by_cases hs : c.isStart (i h') = true
  · rw [couponValue_of_isStart φ' (hst.trans hs), couponValue_of_isStart φ hs,
      ← hφ (hst.trans hs) hs e, val_comp, val_eqToHom, mul_one]
  · unfold couponValue
    rw [dif_neg hs, dif_neg (hst ▸ hs)]

variable (G k) in
noncomputable def vecRTEvaluation : RTEvaluation (SkVec G k) k pivot where
  eval Γ c φ := scalar (∏ᶠ h, couponValue k Γ c φ h)
  eval_empty Γ c φ := hom_ext (finprod_of_isEmpty _)
  eval_rotate := by
    intro H _ Γ c c' φ φ' s l B hs hs' e e' hcol hoff hrot
    apply hom_ext
    simp only [val_scalar]
    let S : Set H := {h | Γ.rotation.SameCycle h s}
    have hsS : Γ.rotation.SameCycle (Γ.rotation.symm s) s :=
      Equiv.Perm.sameCycle_symm_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
    rw [finprod_split _ S, finprod_split (couponValue k Γ c φ) S]
    congr 1
    · rw [finprod_mem_of_support _ S {Γ.rotation.symm s} (Set.singleton_subset_iff.mpr hsS) ?_,
        finprod_mem_of_support _ S {s}
          (Set.singleton_subset_iff.mpr (Equiv.Perm.SameCycle.refl _ _)) ?_,
        finprod_mem_singleton, finprod_mem_singleton, couponValue_of_isStart φ' hs',
        couponValue_of_isStart φ hs]
      · have h := congrArg val hrot
        dsimp only [tensorList_singleton, tensorList_cons_cons, List.cons_append, List.nil_append,
          rotateMultiplicity, LinearMap.coe_mk, AddHom.coe_mk] at h
        have t0 := val_tensorListAppendIso_hom l [B]
        have t1 := val_tensorListAppendIso_inv [B] l
        dsimp only [tensorList_singleton, tensorList_cons_cons,
          List.cons_append, List.nil_append] at t0 t1
        simpa [t0, t1] using h
      · intro x hx hxt
        exact couponValue_of_unique φ hs hx hxt
      · intro x hx hxt
        exact couponValue_of_unique φ' hs' (Equiv.Perm.SameCycle.trans hx hsS.symm) hxt
    · apply finprod_mem_congr rfl
      intro x hx
      obtain ⟨hst, hφ⟩ := hoff x hx
      have e : Γ.signedColors c'.color x = Γ.signedColors c.color x := by rw [hcol]
      by_cases hsx : c.isStart x = true
      · rw [couponValue_of_isStart φ' (hst.trans hsx), couponValue_of_isStart φ hsx,
          ← hφ (hst.trans hsx) hsx e, val_comp, val_eqToHom, mul_one]
      · unfold couponValue
        rw [dif_neg hsx, dif_neg (hst ▸ hsx)]
  eval_contract := by
    intro H H' _ _ Γ Γ' i a c c' φ φ' s' V W X hu hv hs' eu ev e' hR _ hnc hs'eq hφ
    apply hom_ext
    simp only [val_scalar]
    obtain ⟨hi, hrange, -, hR2⟩ := id hR
    have hra : Γ.rotation.SameCycle (Γ.rotation a) a :=
      Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
    have hmem : Γ.rotation a ∈ vertexPair Γ a := Or.inl hra
    have hbm : Γ.edgeInv a ∈ vertexPair Γ a := Or.inr (Equiv.Perm.SameCycle.refl _ _)
    have hdist : Γ.rotation a ≠ Γ.edgeInv a := fun e => hnc (e ▸ hra).symm
    have hs'S : s' ∈ i ⁻¹' vertexPair Γ a := by
      show i s' ∈ vertexPair Γ a
      rw [hs'eq]
      split_ifs
      · exact Or.inr (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))
      · exact hmem
    rw [finprod_split _ (i ⁻¹' vertexPair Γ a),
      finprod_split (couponValue k Γ c φ) (vertexPair Γ a),
      rest_eq Γ Γ' i a φ φ' hR]
    congr 1
    rw [finprod_mem_of_support _ _ {s'} (Set.singleton_subset_iff.mpr hs'S) ?_,
      finprod_mem_singleton,
      finprod_mem_of_support _ _ {Γ.rotation a, Γ.edgeInv a}
        (Set.insert_subset_iff.mpr ⟨hmem, Set.singleton_subset_iff.mpr hbm⟩) ?_,
      finprod_mem_pair hdist, couponValue_of_isStart φ' hs', couponValue_of_isStart φ hu,
      couponValue_of_isStart φ hv]
    · have h := congrArg val hφ
      simp only [compositionMap, LinearMap.mk₂_apply] at h
      dsimp only [tensorList_singleton, tensorList_cons_cons,
        List.cons_append, List.nil_append] at h
      have t0 := val_tensorListAppendIso_hom V [X]
      have t1 := val_tensorListAppendIso_hom [(ᘁX : SkVec G k)] W
      have t2 := val_tensorListAppendIso_inv V W
      dsimp only [tensorList_singleton, tensorList_cons_cons,
        List.cons_append, List.nil_append] at t0 t1 t2
      simpa [t0, t1, t2] using h
    · intro x hx hxt
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxt
      rcases hx with hx | hx
      · exact couponValue_of_unique φ hu (hx.trans hra.symm) hxt.1
      · exact couponValue_of_unique φ hv hx hxt.2
    · intro x hx hxt
      exact couponValue_of_unique φ' hs' (merge_contract Γ Γ' i a hi hrange
        (fun h => (hR2 h).2.2.1) s' hnc hs'eq x hx) hxt
  eval_loop := by
    intro H H' _ _ Γ Γ' i a c c' φ φ' s' V hs hs' e e' hR hra _ hs'eq hφ
    apply hom_ext
    simp only [val_scalar]
    obtain ⟨hi, hrange, -, hR2⟩ := id hR
    have hab : Γ.rotation.SameCycle (Γ.edgeInv a) a := by
      rw [← hra]
      exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
    have htb : Γ.rotation.SameCycle (Γ.rotation (Γ.edgeInv a)) (Γ.edgeInv a) :=
      Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
    have ht : Γ.rotation (Γ.edgeInv a) ∈ vertexPair Γ a := Or.inr htb
    have hs'S : s' ∈ i ⁻¹' vertexPair Γ a := by
      show i s' ∈ vertexPair Γ a
      rw [hs'eq]
      exact ht
    rw [finprod_split _ (i ⁻¹' vertexPair Γ a),
      finprod_split (couponValue k Γ c φ) (vertexPair Γ a),
      rest_eq Γ Γ' i a φ φ' hR]
    congr 1
    rw [finprod_mem_of_support _ _ {s'} (Set.singleton_subset_iff.mpr hs'S) ?_,
      finprod_mem_singleton,
      finprod_mem_of_support _ _ {Γ.rotation (Γ.edgeInv a)} (Set.singleton_subset_iff.mpr ht) ?_,
      finprod_mem_singleton, couponValue_of_isStart φ' hs', couponValue_of_isStart φ hs]
    · have h := congrArg val hφ
      dsimp only [tensorList_singleton, tensorList_cons_cons,
        List.cons_append, List.nil_append] at h
      have t0 := val_tensorListAppendIso_hom V [signedObj (Γ.edgeColor c.color a) (Γ.isOut a),
        signedObj (Γ.edgeColor c.color a) !(Γ.isOut a)]
      dsimp only [tensorList_singleton, tensorList_cons_cons,
        List.cons_append, List.nil_append] at t0
      simpa [t0] using h
    · intro x hx hxt
      have hxa : Γ.rotation.SameCycle x a := hx.elim id fun h => h.trans hab
      exact couponValue_of_unique φ hs (hxa.trans (htb.trans hab).symm) hxt
    · intro x hx hxt
      exact couponValue_of_unique φ' hs' (merge_loop Γ Γ' i a hi hrange
        (fun h => (hR2 h).2.2.1) s' hra hs'eq x hx) hxt
  eval_flower := by
    intro H H' _ _ Γ Γ' i a c c' φ φ' hs e hR hra hrb
    apply hom_ext
    have te := val_eqToHom (G := G) (k := k) (congrArg tensorList e)
    dsimp only [tensorList_singleton, tensorList_cons_cons,
      List.cons_append, List.nil_append] at te ⊢
    simp only [val_scalar, val_comp, te, val_legCap, mul_one]
    obtain ⟨hi, hrange, -, -⟩ := id hR
    have hab : Γ.rotation.SameCycle (Γ.edgeInv a) a := by
      rw [← hra]
      exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
    have hcyc : ∀ x, Γ.rotation.SameCycle x a → x = a ∨ x = Γ.edgeInv a :=
      cycle_induction Γ.rotation a _ (Or.inl rfl) fun y hy =>
        hy.elim (fun h => Or.inr (h ▸ hra)) (fun h => Or.inl (h ▸ hrb))
    rw [finprod_split (couponValue k Γ c φ) (vertexPair Γ a),
      finprod_split (couponValue k Γ' c' φ') (i ⁻¹' vertexPair Γ a), rest_eq Γ Γ' i a φ φ' hR,
      finprod_mem_eq_one_of_forall_eq_one (f := couponValue k Γ' c' φ')
        (s := i ⁻¹' vertexPair Γ a) ?_, one_mul,
      finprod_mem_of_support _ _ {a}
        (Set.singleton_subset_iff.mpr (Or.inl (Equiv.Perm.SameCycle.refl _ _))) ?_,
      finprod_mem_singleton, couponValue_of_isStart φ hs]
    · intro x hx hxt
      exact couponValue_of_unique φ hs (hx.elim id fun h => h.trans hab) hxt
    · intro x hx
      exfalso
      have hr := (mem_range_iff Γ i a hrange _).mp ⟨x, rfl⟩
      rcases hcyc _ (hx.elim id fun h => h.trans hab) with h | h
      · exact hr.1 h
      · exact hr.2 h
  eval_segment := by
    intro H H' _ _ Γ Γ' i a c c' φ φ' X hu hv eu ev hR _ hra hrb
    apply hom_ext
    simp only [val_scalar, val_comp]
    obtain ⟨hi, hrange, -, -⟩ := id hR
    have hne : a ≠ Γ.edgeInv a := (Γ.edgeInv_ne a).symm
    have hcyc : ∀ x, x ∈ vertexPair Γ a → x = a ∨ x = Γ.edgeInv a := by
      intro x hx
      rcases hx with hx | hx
      · exact Or.inl (cycle_induction Γ.rotation a (· = a) rfl
          (fun y hy => by rw [hy]; exact hra) x hx)
      · exact Or.inr (cycle_induction Γ.rotation _ (· = Γ.edgeInv a) rfl
          (fun y hy => by rw [hy]; exact hrb) x hx)
    rw [finprod_split (couponValue k Γ c φ) (vertexPair Γ a),
      finprod_split (couponValue k Γ' c' φ') (i ⁻¹' vertexPair Γ a), rest_eq Γ Γ' i a φ φ' hR,
      finprod_mem_eq_one_of_forall_eq_one (f := couponValue k Γ' c' φ')
        (s := i ⁻¹' vertexPair Γ a) ?_, one_mul,
      finprod_mem_of_support _ _ {a, Γ.edgeInv a}
        (Set.insert_subset_iff.mpr ⟨Or.inl (Equiv.Perm.SameCycle.refl _ _),
          Set.singleton_subset_iff.mpr (Or.inr (Equiv.Perm.SameCycle.refl _ _))⟩) ?_,
      finprod_mem_pair hne, couponValue_of_isStart φ hu, couponValue_of_isStart φ hv]
    · refine Eq.trans ?_ (val_comp _ _).symm
      have te1 := val_eqToHom (G := G) (k := k) (congrArg tensorList eu)
      have te2 := val_eqToHom (G := G) (k := k) (congrArg tensorList ev)
      congr 1
      rw [val_compositionMap_eq]
      congr 1
      · exact (((val_comp _ _).trans (congrArg _ te1)).trans (mul_one _)).symm
      · exact (((val_comp _ _).trans (congrArg _ te2)).trans (mul_one _)).symm
    · intro x hx hxt
      exfalso
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxt
      rcases hcyc _ hx with h | h
      · exact hxt.1 h
      · exact hxt.2 h
    · intro x hx
      exfalso
      have hr := (mem_range_iff Γ i a hrange _).mp ⟨x, rfl⟩
      rcases hcyc _ hx with h | h
      · exact hr.1 h
      · exact hr.2 h

def obj1 : SkVec (ZMod 3) ℚ := (1 : ZMod 3)

noncomputable def flowerCoupon {G : Type} [AddCommGroup G] (X : SkVec G ℚ) (x : ℚ) :
    flowerGraph.Coupons (flowerColoring X)
  | true, _ => mk' x fun hne => absurd ((congrArg (fun l => toG (tensorList l))
      (flower_signedColors X)).trans (add_neg_cancel (toG X))).symm hne
  | false, hs => (Bool.false_ne_true hs).elim

noncomputable def rtEvaluationVecZ3 : RTEvaluation (SkVec (ZMod 3) ℚ) ℚ pivot :=
  vecRTEvaluation (ZMod 3) ℚ

theorem rtEvaluationVecZ3_eval {H : Type} [Finite H] (Γ : SphericalGraph H)
    (c : Γ.Coloring (SkVec (ZMod 3) ℚ)) (φ : Γ.Coupons c) :
    val (rtEvaluationVecZ3.eval Γ c φ) = ∏ᶠ h, couponValue ℚ Γ c φ h := rfl

theorem rtEvaluationVecZ3_flower :
    val (rtEvaluationVecZ3.eval flowerGraph (flowerColoring obj1) (flowerCoupon obj1 2)) = 2 := by
  show ∏ᶠ h, couponValue ℚ flowerGraph (flowerColoring obj1) (flowerCoupon obj1 2) h = 2
  rw [finprod_eq_prod_of_fintype, Fintype.prod_bool]
  show (2 : ℚ) * 1 = 2
  exact mul_one 2

theorem rtEvaluationVecZ3_segment (φ : segmentGraph.Coupons (segmentColoring obj1)) :
    val (rtEvaluationVecZ3.eval segmentGraph (segmentColoring obj1) φ) = 0 := by
  show ∏ᶠ h, couponValue ℚ segmentGraph (segmentColoring obj1) φ h = 0
  rw [finprod_eq_prod_of_fintype, Fintype.prod_bool, couponValue_of_isStart φ rfl]
  rw [val_eq_zero_of_ne (φ true rfl) fun e => absurd (e.trans
    (congrArg (fun l => toG (tensorList l)) (segment_signedColors_true obj1))) (by decide),
    zero_mul]

def obj0 : SkVec (ZMod 3) ℚ := (0 : ZMod 3)

noncomputable def segmentCoupon0 (a b : ℚ) : segmentGraph.Coupons (segmentColoring obj0)
  | true, _ => mk' a fun hne => absurd ((congrArg (fun l => toG (tensorList l))
      (segment_signedColors_true obj0)).trans (by decide)).symm hne
  | false, _ => mk' b fun hne => absurd ((congrArg (fun l => toG (tensorList l))
      (segment_signedColors_false obj0)).trans (by decide)).symm hne

theorem rtEvaluationVecZ3_segment_zero (a b : ℚ) :
    val (rtEvaluationVecZ3.eval segmentGraph (segmentColoring obj0) (segmentCoupon0 a b)) =
      a * b := by
  show ∏ᶠ h, couponValue ℚ segmentGraph (segmentColoring obj0) (segmentCoupon0 a b) h = a * b
  rw [finprod_eq_prod_of_fintype, Fintype.prod_bool, couponValue_of_isStart _ rfl,
    couponValue_of_isStart _ rfl]
  rfl

def thetaColorZ3 : Fin 6 → SkVec (ZMod 3) ℚ :=
  ![(1 : ZMod 3), (2 : ZMod 3), (0 : ZMod 3), (1 : ZMod 3), (0 : ZMod 3), (2 : ZMod 3)]

theorem thetaZ3_legs_sum (h : Fin 6) :
    toG (tensorList (thetaGraph.signedColors thetaColorZ3 h)) = (0 : ZMod 3) := by
  unfold signedColors
  rw [thetaGraph_minimalPeriod]
  revert h
  decide

def thetaColoringZ3 : thetaGraph.Coloring (SkVec (ZMod 3) ℚ) :=
  Coloring.ofLabel thetaGraph thetaVertex 6 (by decide) (by decide) thetaColorZ3
    (fun h => decide (h = 0 ∨ h = 3)) (by decide) (by decide)

def thetaColoringZ3' : thetaGraph.Coloring (SkVec (ZMod 3) ℚ) :=
  Coloring.ofLabel thetaGraph thetaVertex 6 (by decide) (by decide) thetaColorZ3
    (fun h => decide (h = 1 ∨ h = 3)) (by decide) (by decide)

noncomputable def thetaCouponZ3 (c : thetaGraph.Coloring (SkVec (ZMod 3) ℚ))
    (hc : c.color = thetaColorZ3) (a b : ℚ) : thetaGraph.Coupons c :=
  fun h _ => mk' (if h.val < 3 then a else b) fun hne => absurd ((congrArg
    (fun f => toG (tensorList (thetaGraph.signedColors f h))) hc).trans (thetaZ3_legs_sum h)).symm
    hne

theorem rtEvaluationVecZ3_theta (a b : ℚ) :
    val (rtEvaluationVecZ3.eval thetaGraph thetaColoringZ3
      (thetaCouponZ3 thetaColoringZ3 rfl a b)) = a * b := by
  show ∏ᶠ h, couponValue ℚ thetaGraph thetaColoringZ3 (thetaCouponZ3 thetaColoringZ3 rfl a b) h
    = a * b
  rw [finprod_eq_prod_of_fintype, Fin.prod_univ_six]
  show a * 1 * 1 * b * 1 * 1 = a * b
  rw [mul_one, mul_one, mul_one, mul_one]

theorem rtEvaluationVecZ3_theta_start_moved (a b : ℚ) :
    val (rtEvaluationVecZ3.eval thetaGraph thetaColoringZ3'
      (thetaCouponZ3 thetaColoringZ3' rfl a b)) = a * b := by
  show ∏ᶠ h, couponValue ℚ thetaGraph thetaColoringZ3' (thetaCouponZ3 thetaColoringZ3' rfl a b) h
    = a * b
  rw [finprod_eq_prod_of_fintype, Fin.prod_univ_six]
  show 1 * a * 1 * b * 1 * 1 = a * b
  rw [one_mul, mul_one, mul_one, mul_one]

def thetaGraphRev : SphericalGraph (Fin 6) :=
  { thetaGraph with
    isOut := ![true, false, true, false, false, true]
    isOut_edgeInv := by decide }

def thetaRevColoringZ3 : thetaGraphRev.Coloring (SkVec (ZMod 3) ℚ) :=
  Coloring.ofLabel thetaGraphRev thetaVertex 6 (by decide) (by decide) thetaColorZ3
    (fun h => decide (h = 0 ∨ h = 3)) (by decide) (by decide)

theorem rtEvaluationVecZ3_thetaRev (φ : thetaGraphRev.Coupons thetaRevColoringZ3) :
    val (rtEvaluationVecZ3.eval thetaGraphRev thetaRevColoringZ3 φ) = 0 := by
  show ∏ᶠ h, couponValue ℚ thetaGraphRev thetaRevColoringZ3 φ h = 0
  have hA : toG (tensorList (thetaGraphRev.signedColors thetaColorZ3 0)) ≠ (0 : ZMod 3) := by
    unfold signedColors
    rw [show thetaGraphRev.rotation = thetaGraph.rotation from rfl, thetaGraph_minimalPeriod]
    decide
  rw [finprod_eq_prod_of_fintype, Fin.prod_univ_six, couponValue_of_isStart φ rfl,
    val_eq_zero_of_ne (φ 0 rfl) fun e => hA e.symm, zero_mul, zero_mul, zero_mul, zero_mul,
    zero_mul]

end SphericalGraph.VecGRT

noncomputable section

namespace SphericalGraph.MatVecRT

section MatVecDefs

open CategoryTheory MonoidalCategory SphericalGraph
open scoped Canon.Models.MatVec
open Canon.Models.MatVecStateSum

def mvPivot : ∀ X : MV, X ≅ ᘁ(ᘁX : MV) := fun X => PivotalCategory.pivot X

section defs

variable {H : Type} [Finite H] (Γ : SphericalGraph H) (c : Γ.Coloring MV)

def Lab : Type := ∀ h : {h : H // Γ.isOut h = true}, (c.color h.1).I

abbrev legObj (d : H) : MV := signedObj (Γ.edgeColor c.color d) (Γ.isOut d)

def legCov (σ : Lab Γ c) (d : H) : legObj Γ c d ⟶ 𝟙_ MV :=
  match h : Γ.isOut d with
  | true => by
      unfold legObj edgeColor; rw [h]
      exact Canon.Models.MatVec.col (σ ⟨d, h⟩)
  | false => by
      have h' : Γ.isOut (Γ.edgeInv d) = true := by rw [Γ.isOut_edgeInv, h]; rfl
      unfold legObj edgeColor; rw [h]
      exact Canon.Models.MatVec.col (X := ᘁ(c.color (Γ.edgeInv d))) (σ ⟨Γ.edgeInv d, h'⟩)

def dartsCov (σ : Lab Γ c) : (ds : List H) → (tensorList (ds.map (legObj Γ c)) ⟶ 𝟙_ MV)
  | [] => 𝟙 _
  | [d] => legCov Γ c σ d
  | d :: e :: ds => (legCov Γ c σ d ⊗ₘ dartsCov σ (e :: ds)) ≫ (λ_ _).hom

def dartsFrom (s : H) : List H :=
  (List.range (Function.minimalPeriod Γ.rotation s)).map fun n => (Γ.rotation ^ n) s

theorem signedColors_eq (s : H) :
    Γ.signedColors c.color s = (dartsFrom Γ s).map (legObj Γ c) := by
  simp only [signedColors, dartsFrom, List.map_map]; rfl

def couponEntry (σ : Lab Γ c) (s : H) (φ : MultiplicitySpace (Γ.signedColors c.color s)) : ℚ :=
  Canon.Models.MatVec.mat (φ ≫ eqToHom (congrArg tensorList (signedColors_eq Γ c s)) ≫
    dartsCov Γ c σ (dartsFrom Γ s)) PUnit.unit PUnit.unit

open scoped Classical in
def stateSum (φ : Γ.Coupons c) : ℚ :=
  ∑ᶠ σ : Lab Γ c, ∏ᶠ s : H, if hs : c.isStart s = true then couponEntry Γ c σ s (φ s hs) else 1

def stateSumHom (φ : Γ.Coupons c) : 𝟙_ MV ⟶ 𝟙_ MV := stateSum Γ c φ • 𝟙 (𝟙_ MV)

def legLab (σ : Lab Γ c) (d : H) : (legObj Γ c d).I :=
  match h : Γ.isOut d with
  | true => by
      unfold legObj edgeColor; rw [h]
      exact σ ⟨d, h⟩
  | false => by
      have h' : Γ.isOut (Γ.edgeInv d) = true := by rw [Γ.isOut_edgeInv, h]; rfl
      unfold legObj edgeColor; rw [h]
      exact (σ ⟨Γ.edgeInv d, h'⟩ : (c.color (Γ.edgeInv d)).I)

def dartsIdx (σ : Lab Γ c) : (ds : List H) → Idx (ds.map (legObj Γ c))
  | [] => PUnit.unit
  | [d] => legLab Γ c σ d
  | d :: e :: ds => (legLab Γ c σ d, dartsIdx σ (e :: ds))

def labRestrict {H' : Type} [Finite H'] {Γ' : SphericalGraph H'} {c' : Γ'.Coloring MV}
    {i : H' → H} (hcol : c'.color = c.color ∘ i) (hout : ∀ h, Γ'.isOut h = Γ.isOut (i h))
    (σ : Lab Γ c) : Lab Γ' c' := fun h =>
  cast (congrArg (fun X : MV => X.I) (congrFun hcol h.1)).symm
    (σ ⟨i h.1, (hout h.1).symm.trans h.2⟩)

end defs

def LegCovEqCol : Prop :=
  ∀ {H : Type} [Finite H] (Γ : SphericalGraph H) (c : Γ.Coloring MV) (σ : Lab Γ c) (d : H),
    legCov Γ c σ d = Canon.Models.MatVec.col (legLab Γ c σ d)

def DartsCovEq : Prop :=
  ∀ {H : Type} [Finite H] (Γ : SphericalGraph H) (c : Γ.Coloring MV) (σ : Lab Γ c) (ds : List H),
    dartsCov Γ c σ ds = legsCov (ds.map (legObj Γ c)) (dartsIdx Γ c σ ds)

def CouponEntryEq : Prop :=
  ∀ {H : Type} [Finite H] (Γ : SphericalGraph H) (c : Γ.Coloring MV) (σ : Lab Γ c) (s : H)
    (φ : MultiplicitySpace (Γ.signedColors c.color s)),
    couponEntry Γ c σ s φ = entry φ
      (cast (congrArg Idx (signedColors_eq Γ c s)).symm (dartsIdx Γ c σ (dartsFrom Γ s)))

def LegObjRemoval : Prop :=
  ∀ {H H' : Type} [Finite H] [Finite H'] (Γ : SphericalGraph H) (Γ' : SphericalGraph H')
    (i : H' → H) (a : H) (c : Γ.Coloring MV) (c' : Γ'.Coloring MV) (φ : Γ.Coupons c)
    (φ' : Γ'.Coupons c'), Γ.IsEdgeRemoval Γ' i a φ φ' → ∀ h, legObj Γ' c' h = legObj Γ c (i h)

def LegLabRestrict : Prop :=
  ∀ {H H' : Type} [Finite H] [Finite H'] (Γ : SphericalGraph H) (Γ' : SphericalGraph H')
    (i : H' → H) (a : H) (c : Γ.Coloring MV) (c' : Γ'.Coloring MV) (φ : Γ.Coupons c)
    (φ' : Γ'.Coupons c') (hR : Γ.IsEdgeRemoval Γ' i a φ φ') (σ : Lab Γ c) (h : H'),
    HEq (legLab Γ' c' (labRestrict Γ c hR.2.2.1 (fun h => (hR.2.2.2 h).2.1) σ) h)
      (legLab Γ c σ (i h))

def LabSplit : Prop :=
  ∀ {H H' : Type} [Finite H] [Finite H'] (Γ : SphericalGraph H) (Γ' : SphericalGraph H')
    (i : H' → H) (a : H) (c : Γ.Coloring MV) (c' : Γ'.Coloring MV) (φ : Γ.Coupons c)
    (φ' : Γ'.Coupons c') (hR : Γ.IsEdgeRemoval Γ' i a φ φ') (ha : Γ.isOut a = true),
    Function.Bijective fun σ : Lab Γ c =>
      (labRestrict Γ c hR.2.2.1 (fun h => (hR.2.2.2 h).2.1) σ, σ ⟨a, ha⟩)

def LabSplitInv : Prop :=
  ∀ {H H' : Type} [Finite H] [Finite H'] (Γ : SphericalGraph H) (Γ' : SphericalGraph H')
    (i : H' → H) (a : H) (c : Γ.Coloring MV) (c' : Γ'.Coloring MV) (φ : Γ.Coupons c)
    (φ' : Γ'.Coupons c') (hR : Γ.IsEdgeRemoval Γ' i a φ φ')
    (ha : Γ.isOut (Γ.edgeInv a) = true),
    Function.Bijective fun σ : Lab Γ c =>
      (labRestrict Γ c hR.2.2.1 (fun h => (hR.2.2.2 h).2.1) σ, σ ⟨Γ.edgeInv a, ha⟩)

def LegCapTrue : Prop :=
  ∀ (X : MV) (i j : X.I), Canon.Models.MatVec.mat (legCap mvPivot X true)
    ((i, j) : (signedObj X true ⊗ signedObj X (!true)).I) PUnit.unit = if i = j then 1 else 0

def LegCapFalse : Prop :=
  ∀ (X : MV) (i j : X.I), Canon.Models.MatVec.mat (legCap mvPivot X false)
    ((i, j) : (signedObj X false ⊗ signedObj X (!false)).I) PUnit.unit = if i = j then 1 else 0

def DartsIdxAppend : Prop :=
  ∀ {H : Type} [Finite H] (Γ : SphericalGraph H) (c : Γ.Coloring MV) (σ : Lab Γ c)
    (ds es : List H),
    HEq (dartsIdx Γ c σ (ds ++ es))
      (idxAppend (ds.map (legObj Γ c)) (es.map (legObj Γ c)) (dartsIdx Γ c σ ds)
        (dartsIdx Γ c σ es))

def DartsIdxRestrict : Prop :=
  ∀ {H H' : Type} [Finite H] [Finite H'] (Γ : SphericalGraph H) (Γ' : SphericalGraph H')
    (i : H' → H) (a : H) (c : Γ.Coloring MV) (c' : Γ'.Coloring MV) (φ : Γ.Coupons c)
    (φ' : Γ'.Coupons c') (hR : Γ.IsEdgeRemoval Γ' i a φ φ') (σ : Lab Γ c) (ds : List H'),
    HEq (dartsIdx Γ' c' (labRestrict Γ c hR.2.2.1 (fun h => (hR.2.2.2 h).2.1) σ) ds)
      (dartsIdx Γ c σ (ds.map i))

structure M1Props : Prop where
  legCov_eq_col : LegCovEqCol
  dartsCov_eq : DartsCovEq
  couponEntry_eq : CouponEntryEq
  legObj_removal : LegObjRemoval
  legLab_restrict : LegLabRestrict
  lab_split : LabSplit
  lab_split_inv : LabSplitInv
  legCap_true : LegCapTrue
  legCap_false : LegCapFalse
  dartsIdx_append : DartsIdxAppend
  dartsIdx_restrict : DartsIdxRestrict

def DartsFromNeNil : Prop :=
  ∀ {H : Type} [Finite H] (Γ : SphericalGraph H) (s : H), dartsFrom Γ s ≠ []

def DartsFromRotationSymm : Prop :=
  ∀ {H : Type} [Finite H] (Γ : SphericalGraph H) (s : H),
    dartsFrom Γ (Γ.rotation.symm s) = Γ.rotation.symm s :: (dartsFrom Γ s).dropLast

def DartsFromRemoval : Prop :=
  ∀ {H H' : Type} [Finite H] [Finite H'] (Γ : SphericalGraph H) (Γ' : SphericalGraph H')
    (i : H' → H) (a : H) {c : Γ.Coloring MV} {c' : Γ'.Coloring MV} (φ : Γ.Coupons c)
    (φ' : Γ'.Coupons c'), Γ.IsEdgeRemoval Γ' i a φ φ' → ∀ h : H',
    ¬ Γ.rotation.SameCycle (i h) a → ¬ Γ.rotation.SameCycle (i h) (Γ.edgeInv a) →
    (dartsFrom Γ' h).map i = dartsFrom Γ (i h)

open scoped Classical in
def DartsFromMerge : Prop :=
  ∀ {H H' : Type} [Finite H] [Finite H'] (Γ : SphericalGraph H) (Γ' : SphericalGraph H')
    (i : H' → H) (a : H) {c : Γ.Coloring MV} {c' : Γ'.Coloring MV} (φ : Γ.Coupons c)
    (φ' : Γ'.Coupons c') (s' : H'), Γ.IsEdgeRemoval Γ' i a φ φ' →
    ¬ Γ.rotation.SameCycle a (Γ.edgeInv a) →
    i s' = (if Γ.rotation a = a then Γ.rotation (Γ.edgeInv a) else Γ.rotation a) →
    (dartsFrom Γ' s').map i =
      (dartsFrom Γ (Γ.rotation a)).dropLast ++ (dartsFrom Γ (Γ.edgeInv a)).tail

def DartsFromLoop : Prop :=
  ∀ {H H' : Type} [Finite H] [Finite H'] (Γ : SphericalGraph H) (Γ' : SphericalGraph H')
    (i : H' → H) (a : H) {c : Γ.Coloring MV} {c' : Γ'.Coloring MV} (φ : Γ.Coupons c)
    (φ' : Γ'.Coupons c') (s' : H'), Γ.IsEdgeRemoval Γ' i a φ φ' →
    Γ.rotation a = Γ.edgeInv a → Γ.rotation (Γ.edgeInv a) ≠ a →
    i s' = Γ.rotation (Γ.edgeInv a) →
    (dartsFrom Γ' s').map i = (dartsFrom Γ (Γ.rotation (Γ.edgeInv a))).dropLast.dropLast

structure M2Props : Prop where
  dartsFrom_ne_nil : DartsFromNeNil
  dartsFrom_rotation_symm : DartsFromRotationSymm
  dartsFrom_removal : DartsFromRemoval
  dartsFrom_merge : DartsFromMerge
  dartsFrom_loop : DartsFromLoop

def LawEmpty : Prop :=
  ∀ {H : Type} [Finite H] [IsEmpty H] (Γ : SphericalGraph H) c φ, stateSum Γ c φ = 1

def LawRotate : Prop :=
  ∀ {H : Type} [Finite H] (Γ : SphericalGraph H) (c c' : Γ.Coloring MV)
    φ φ' s l B hs hs' (e : Γ.signedColors c.color s = l ++ [B])
    (e' : Γ.signedColors c'.color (Γ.rotation.symm s) = B :: l),
    c'.color = c.color →
    (∀ h, ¬ Γ.rotation.SameCycle h s → c'.isStart h = c.isStart h ∧ ∀ hs' hs
      (e : Γ.signedColors c'.color h = Γ.signedColors c.color h),
      φ' h hs' ≫ eqToHom (congrArg tensorList e) = φ h hs) →
    φ' _ hs' ≫ eqToHom (congrArg tensorList e') =
      rotateMultiplicity ℚ l B (mvPivot B) (φ s hs ≫ eqToHom (congrArg tensorList e)) →
    stateSum Γ c' φ' = stateSum Γ c φ

open scoped Classical in
def LawContract : Prop :=
  ∀ {H H' : Type} [Finite H] [Finite H'] (Γ : SphericalGraph H)
    (Γ' : SphericalGraph H') i a (c : Γ.Coloring MV) (c' : Γ'.Coloring MV) φ φ' s' V W X hu hv
    hs' (eu : Γ.signedColors c.color (Γ.rotation a) = V ++ [X])
    (ev : Γ.signedColors c.color (Γ.edgeInv a) = (ᘁX : MV) :: W)
    (e' : Γ'.signedColors c'.color s' = V ++ W),
    Γ.IsEdgeRemoval Γ' i a φ φ' → Γ.isOut a → ¬ Γ.rotation.SameCycle a (Γ.edgeInv a) →
    i s' = (if Γ.rotation a = a then Γ.rotation (Γ.edgeInv a) else Γ.rotation a) →
    φ' s' hs' ≫ eqToHom (congrArg tensorList e') = compositionMap ℚ V W X
      (φ _ hu ≫ eqToHom (congrArg tensorList eu)) (φ _ hv ≫ eqToHom (congrArg tensorList ev)) →
    stateSum Γ' c' φ' = stateSum Γ c φ

def LawLoop : Prop :=
  ∀ {H H' : Type} [Finite H] [Finite H'] (Γ : SphericalGraph H)
    (Γ' : SphericalGraph H') i a (c : Γ.Coloring MV) (c' : Γ'.Coloring MV) φ φ' s' V hs hs'
    (e : Γ.signedColors c.color (Γ.rotation (Γ.edgeInv a)) =
      V ++ [signedObj (Γ.edgeColor c.color a) (Γ.isOut a),
        signedObj (Γ.edgeColor c.color a) !(Γ.isOut a)])
    (e' : Γ'.signedColors c'.color s' = V),
    Γ.IsEdgeRemoval Γ' i a φ φ' → Γ.rotation a = Γ.edgeInv a → Γ.rotation (Γ.edgeInv a) ≠ a →
    i s' = Γ.rotation (Γ.edgeInv a) →
    φ' s' hs' ≫ eqToHom (congrArg tensorList e') = φ _ hs ≫ eqToHom (congrArg tensorList e) ≫
      (tensorListAppendIso V _).hom ≫ tensorList V ◁ legCap mvPivot _ _ ≫ (ρ_ _).hom →
    stateSum Γ' c' φ' = stateSum Γ c φ

def LawFlower : Prop :=
  ∀ {H H' : Type} [Finite H] [Finite H'] (Γ : SphericalGraph H)
    (Γ' : SphericalGraph H') i a (c : Γ.Coloring MV) (c' : Γ'.Coloring MV) φ φ' hs
    (e : Γ.signedColors c.color a =
      [signedObj (Γ.edgeColor c.color a) (Γ.isOut a),
        signedObj (Γ.edgeColor c.color a) !(Γ.isOut a)]),
    Γ.IsEdgeRemoval Γ' i a φ φ' → Γ.rotation a = Γ.edgeInv a → Γ.rotation (Γ.edgeInv a) = a →
    stateSum Γ c φ =
      scal (φ a hs ≫ eqToHom (congrArg tensorList e) ≫ legCap mvPivot _ _) * stateSum Γ' c' φ'

def LawSegment : Prop :=
  ∀ {H H' : Type} [Finite H] [Finite H'] (Γ : SphericalGraph H)
    (Γ' : SphericalGraph H') i a (c : Γ.Coloring MV) (c' : Γ'.Coloring MV) φ φ' X hu hv
    (eu : Γ.signedColors c.color a = [X])
    (ev : Γ.signedColors c.color (Γ.edgeInv a) = [(ᘁX : MV)]),
    Γ.IsEdgeRemoval Γ' i a φ φ' → Γ.isOut a → Γ.rotation a = a →
    Γ.rotation (Γ.edgeInv a) = Γ.edgeInv a →
    stateSum Γ c φ = scal (compositionMap ℚ [] [] X (φ a hu ≫ eqToHom (congrArg tensorList eu))
      (φ _ hv ≫ eqToHom (congrArg tensorList ev))) * stateSum Γ' c' φ'

structure M3Props : Prop where
  law_empty : LawEmpty
  law_rotate : LawRotate
  law_contract : LawContract
  law_loop : LawLoop
  law_flower : LawFlower
  law_segment : LawSegment

def FlowerTwo : Prop :=
  ∀ φ : flowerGraph.Coupons (flowerColoring Canon.Models.MatVec.plane),
    φ true rfl ≫ eqToHom (congrArg tensorList (flower_signedColors Canon.Models.MatVec.plane)) =
      legCup mvPivot Canon.Models.MatVec.plane true →
    stateSum flowerGraph (flowerColoring Canon.Models.MatVec.plane) φ = 2

end MatVecDefs

section MatVecDown

open CategoryTheory MonoidalCategory SphericalGraph
open scoped Canon.Models.MatVec
open Canon.Models.MatVecStateSum Canon.Models.MatVec

open CategoryTheory MonoidalCategory SphericalGraph
open scoped Canon.Models.MatVec
open Canon.Models.MatVecStateSum Canon.Models.MatVec

theorem dartsFromNeNil : DartsFromNeNil := by
  intro H _ Γ s h
  have hn : 0 < orderOf Γ.rotation := orderOf_pos Γ.rotation
  have hp : Function.IsPeriodicPt Γ.rotation (orderOf Γ.rotation) s := by
    unfold Function.IsPeriodicPt Function.IsFixedPt
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
    rfl
  have hm := Function.minimalPeriod_pos_of_mem_periodicPts ⟨_, hn, hp⟩
  have hl := congrArg List.length h
  rw [dartsFrom, List.length_map, List.length_range, List.length_nil] at hl
  omega

theorem mpr_col (A B : MV) (e : A = B) (h1 : (A ⟶ 𝟙_ MV) = (B ⟶ 𝟙_ MV)) (h2 : A.I = B.I)
    (x : B.I) : h1.mpr (col x) = col (h2.mpr x) := by
  subst e
  rfl

theorem legCovEqCol : LegCovEqCol := by
  intro H _ Γ c σ d
  unfold legCov legLab
  split
  · next h =>
    refine mpr_col _ _ ?_ ?_ ?_ _ <;> rw [h]
  · next h =>
    refine mpr_col _ _ ?_ ?_ ?_ _ <;> (rw [h]; rfl)

open CategoryTheory MonoidalCategory SphericalGraph
open scoped Canon.Models.MatVec
open Canon.Models.MatVecStateSum Canon.Models.MatVec

theorem dartsCovEq_aux {H : Type} [Finite H] (Γ : SphericalGraph H) (c : Γ.Coloring MV)
    (σ : Lab Γ c) : ∀ ds : List H,
    dartsCov Γ c σ ds = legsCov (ds.map (legObj Γ c)) (dartsIdx Γ c σ ds)
  | [] => rfl
  | [d] => legCovEqCol Γ c σ d
  | d :: e :: ds => by
      rw [dartsCov, dartsCovEq_aux Γ c σ (e :: ds), legCovEqCol Γ c σ d]
      rfl

theorem dartsCovEq : DartsCovEq := fun Γ c σ ds => dartsCovEq_aux Γ c σ ds

theorem mem_periodicPts {H : Type} [Finite H] (ρ : Equiv.Perm H) (x : H) :
    x ∈ Function.periodicPts ρ := by
  refine ⟨orderOf ρ, orderOf_pos ρ, ?_⟩
  unfold Function.IsPeriodicPt Function.IsFixedPt
  rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
  rfl

open CategoryTheory MonoidalCategory SphericalGraph
open scoped Canon.Models.MatVec
open Canon.Models.MatVecStateSum Canon.Models.MatVec

theorem couponEntryEq_of (h2 : DartsCovEq) (hE : EntryEqToHom) (hL : ScalCompLegsCov) :
    CouponEntryEq := by
  intro H _ Γ c σ s φ
  rw [couponEntry, h2 Γ c σ (dartsFrom Γ s), ← Category.assoc]
  exact (hL _ _ _).trans (hE _ _ (signedColors_eq Γ c s) φ _)

theorem couponEntryEq : CouponEntryEq :=
  couponEntryEq_of dartsCovEq entryEqToHom scalCompLegsCov

theorem legCapTrue : LegCapTrue := fun _ _ _ => rfl

theorem legCapFalse_of (h8 : EntryCapPivot) : LegCapFalse := fun X i j => h8 X i j

theorem legCapFalse : LegCapFalse := legCapFalse_of entryCapPivot

end MatVecDown

section MatVecM1

open CategoryTheory MonoidalCategory SphericalGraph
open scoped Canon.Models.MatVec
open Canon.Models.MatVecStateSum Canon.Models.MatVec

theorem heq_apply {α : Type} {β : α → Type} (f : ∀ x, β x) {x y : α} (e : x = y) :
    HEq (f x) (f y) := by
  subst e
  rfl

theorem heq_pair {A A' B B' : Type} {x : A} {x' : A'} {y : B} {y' : B'} (hx : HEq x x')
    (hy : HEq y y') : HEq (x, y) (x', y') := by
  cases hx
  cases hy
  rfl

theorem isOut_edgeInv_of_false {H : Type} [Finite H] (Γ : SphericalGraph H) {d : H}
    (h : Γ.isOut d = false) : Γ.isOut (Γ.edgeInv d) = true := by
  rw [Γ.isOut_edgeInv, h]
  rfl

theorem isOut_edgeInv_of_true {H : Type} [Finite H] (Γ : SphericalGraph H) {d : H}
    (h : Γ.isOut d = true) : Γ.isOut (Γ.edgeInv d) = false := by
  rw [Γ.isOut_edgeInv, h]
  rfl

theorem isOut_eq_false_of_edgeInv {H : Type} [Finite H] (Γ : SphericalGraph H) {d : H}
    (h : Γ.isOut (Γ.edgeInv d) = true) : Γ.isOut d = false := by
  rw [Γ.isOut_edgeInv] at h
  cases hd : Γ.isOut d
  · rfl
  · rw [hd] at h
    exact absurd h (by decide)

theorem legLab_heq_of_true {H : Type} [Finite H] (Γ : SphericalGraph H) (c : Γ.Coloring MV)
    (σ : Lab Γ c) (d : H) (h : Γ.isOut d = true) : HEq (legLab Γ c σ d) (σ ⟨d, h⟩) := by
  unfold legLab
  split
  · rw [eq_mpr_eq_cast]
    exact cast_heq _ _
  · next h' => exact absurd (h.symm.trans h') (by decide)

theorem legLab_heq_of_false {H : Type} [Finite H] (Γ : SphericalGraph H) (c : Γ.Coloring MV)
    (σ : Lab Γ c) (d : H) (h : Γ.isOut d = false) (h' : Γ.isOut (Γ.edgeInv d) = true) :
    HEq (legLab Γ c σ d) (σ ⟨Γ.edgeInv d, h'⟩) := by
  unfold legLab
  split
  · next h'' => exact absurd (h.symm.trans h'') (by decide)
  · rw [eq_mpr_eq_cast]
    exact cast_heq _ _

theorem legLab_heq {H : Type} [Finite H] (Γ : SphericalGraph H) (c : Γ.Coloring MV)
    (σ : Lab Γ c) (d : H) (p : {h : H // Γ.isOut h = true}) (hp : p.1 = d ∨ p.1 = Γ.edgeInv d) :
    HEq (legLab Γ c σ d) (σ p) := by
  cases hd : Γ.isOut d
  · refine (legLab_heq_of_false Γ c σ d hd (isOut_edgeInv_of_false Γ hd)).trans
      (heq_apply σ (Subtype.ext ?_))
    rcases hp with hp | hp
    · exact absurd ((hp ▸ p.2).symm.trans hd) (by decide)
    · exact hp.symm
  · refine (legLab_heq_of_true Γ c σ d hd).trans (heq_apply σ (Subtype.ext ?_))
    rcases hp with hp | hp
    · exact hp.symm
    · exact absurd ((hp ▸ p.2).symm.trans (isOut_edgeInv_of_true Γ hd)) (by decide)

theorem legObj_I {H : Type} [Finite H] (Γ : SphericalGraph H) (c : Γ.Coloring MV) (d : H)
    (p : {h : H // Γ.isOut h = true}) (hp : p.1 = d ∨ p.1 = Γ.edgeInv d) :
    (legObj Γ c d).I = (c.color p.1).I := by
  unfold legObj edgeColor
  cases hd : Γ.isOut d
  · rcases hp with hp | hp
    · exact absurd ((hp ▸ p.2).symm.trans hd) (by decide)
    · rw [hp]
      rfl
  · rcases hp with hp | hp
    · rw [hp]
      rfl
    · exact absurd ((hp ▸ p.2).symm.trans (isOut_edgeInv_of_true Γ hd)) (by decide)

theorem labRestrict_heq {H H' : Type} [Finite H] [Finite H'] {Γ : SphericalGraph H}
    (c : Γ.Coloring MV) {Γ' : SphericalGraph H'} {c' : Γ'.Coloring MV} {i : H' → H}
    (hcol : c'.color = c.color ∘ i) (hout : ∀ h, Γ'.isOut h = Γ.isOut (i h)) (σ : Lab Γ c)
    (h : {h : H' // Γ'.isOut h = true}) :
    HEq (labRestrict Γ c hcol hout σ h) (σ ⟨i h.1, (hout h.1).symm.trans h.2⟩) :=
  cast_heq _ _

theorem legObjRemoval : LegObjRemoval := by
  intro H H' _ _ Γ Γ' i a c c' φ φ' hR h
  obtain ⟨-, -, hcol, hR⟩ := hR
  unfold legObj edgeColor
  rw [(hR h).2.1, hcol, Function.comp_apply, Function.comp_apply, (hR h).1]

theorem legLabRestrict : LegLabRestrict := by
  intro H H' _ _ Γ Γ' i a c c' φ φ' hR σ h
  have hout := (hR.2.2.2 h).2.1
  cases hb : Γ'.isOut h
  · have hb' : Γ.isOut (i h) = false := hout.symm.trans hb
    refine (legLab_heq_of_false Γ' c' _ h hb (isOut_edgeInv_of_false Γ' hb)).trans
      ((labRestrict_heq c _ _ σ _).trans ?_)
    refine HEq.trans ?_ (legLab_heq_of_false Γ c σ (i h) hb' (isOut_edgeInv_of_false Γ hb')).symm
    exact heq_apply σ (Subtype.ext (hR.2.2.2 h).1)
  · exact (legLab_heq_of_true Γ' c' _ h hb).trans ((labRestrict_heq c _ _ σ _).trans
      (legLab_heq_of_true Γ c σ (i h) (hout.symm.trans hb)).symm)

theorem dartsIdxAppend_aux {H : Type} [Finite H] (Γ : SphericalGraph H) (c : Γ.Coloring MV)
    (σ : Lab Γ c) : ∀ ds es : List H,
    HEq (dartsIdx Γ c σ (ds ++ es))
      (idxAppend (ds.map (legObj Γ c)) (es.map (legObj Γ c)) (dartsIdx Γ c σ ds)
        (dartsIdx Γ c σ es))
  | [], _ => HEq.rfl
  | [_], [] => HEq.rfl
  | [_], _ :: _ => HEq.rfl
  | d :: e :: ds, es =>
      heq_pair (HEq.refl (legLab Γ c σ d)) (dartsIdxAppend_aux Γ c σ (e :: ds) es)

theorem dartsIdxAppend : DartsIdxAppend := fun Γ c σ ds es => dartsIdxAppend_aux Γ c σ ds es

theorem dartsIdxRestrict_aux {H H' : Type} [Finite H] [Finite H'] (Γ : SphericalGraph H)
    (Γ' : SphericalGraph H') (i : H' → H) (a : H) (c : Γ.Coloring MV) (c' : Γ'.Coloring MV)
    (φ : Γ.Coupons c) (φ' : Γ'.Coupons c') (hR : Γ.IsEdgeRemoval Γ' i a φ φ') (σ : Lab Γ c) :
    ∀ ds : List H',
    HEq (dartsIdx Γ' c' (labRestrict Γ c hR.2.2.1 (fun h => (hR.2.2.2 h).2.1) σ) ds)
      (dartsIdx Γ c σ (ds.map i))
  | [] => HEq.rfl
  | [d] => legLabRestrict Γ Γ' i a c c' φ φ' hR σ d
  | d :: e :: ds => heq_pair (legLabRestrict Γ Γ' i a c c' φ φ' hR σ d)
      (dartsIdxRestrict_aux Γ Γ' i a c c' φ φ' hR σ (e :: ds))

theorem dartsIdxRestrict : DartsIdxRestrict := fun Γ Γ' i a c c' φ φ' hR σ ds =>
  dartsIdxRestrict_aux Γ Γ' i a c c' φ φ' hR σ ds

open scoped Classical in
theorem bijective_split {P Q : Type} {β : P → Type} {γ : Q → Type} (j : Q → P)
    (hj : Function.Injective j) (p0 : P) (hp0 : ∀ q, j q ≠ p0)
    (hcov : ∀ p, p ≠ p0 → ∃ q, j q = p) (e : ∀ q, γ q = β (j q)) :
    Function.Bijective fun σ : (∀ p, β p) =>
      ((fun q => cast (e q).symm (σ (j q)) : ∀ q, γ q), σ p0) := by
  constructor
  · intro σ τ hστ
    have h1 := congrArg Prod.fst hστ
    have h2 : σ p0 = τ p0 := congrArg Prod.snd hστ
    funext p
    by_cases hp : p = p0
    · subst hp
      exact h2
    · obtain ⟨q, rfl⟩ := hcov p hp
      exact (cast_inj _).mp (congrFun h1 q)
  · rintro ⟨τ, x⟩
    refine ⟨fun p => if hp : p = p0 then cast (congrArg β hp).symm x else
      cast ((e _).trans (congrArg β (hcov p hp).choose_spec)) (τ (hcov p hp).choose), ?_⟩
    refine Prod.ext (funext fun q => ?_) ?_
    · apply eq_of_heq
      refine (cast_heq _ _).trans ?_
      show HEq (dite (j q = p0) _ _) (τ q)
      rw [dif_neg (hp0 q)]
      exact (cast_heq _ _).trans (heq_apply τ (hj (hcov (j q) (hp0 q)).choose_spec))
    · show dite (p0 = p0) _ _ = x
      rw [dif_pos rfl]
      rfl

theorem labSplit_of {H H' : Type} [Finite H] [Finite H'] (Γ : SphericalGraph H)
    (Γ' : SphericalGraph H') (i : H' → H) (a : H) (c : Γ.Coloring MV) (c' : Γ'.Coloring MV)
    (φ : Γ.Coupons c) (φ' : Γ'.Coupons c') (hR : Γ.IsEdgeRemoval Γ' i a φ φ')
    (p0 : {h : H // Γ.isOut h = true}) (hp : p0.1 = a ∨ p0.1 = Γ.edgeInv a)
    (hother : ∀ h : H, Γ.isOut h = true → h ≠ p0.1 → h ≠ a ∧ h ≠ Γ.edgeInv a) :
    Function.Bijective fun σ : Lab Γ c =>
      (labRestrict Γ c hR.2.2.1 (fun h => (hR.2.2.2 h).2.1) σ, σ p0) := by
  obtain ⟨hi, hrange, hcol, hR2⟩ := id hR
  have hmem := TrivRT.mem_range_iff Γ i a hrange
  refine bijective_split (β := fun p : {h : H // Γ.isOut h = true} => (c.color p.1).I)
    (γ := fun q : {h : H' // Γ'.isOut h = true} => (c'.color q.1).I)
    (fun q => ⟨i q.1, ((hR2 q.1).2.1).symm.trans q.2⟩) ?_ p0 ?_ ?_
    (fun q => congrArg (fun X : MV => X.I) (congrFun hcol q.1))
  · intro q q' hq
    exact Subtype.ext (hi (congrArg Subtype.val hq))
  · intro q hq
    have hn := (hmem (i q.1)).mp ⟨q.1, rfl⟩
    have hq' : i q.1 = p0.1 := congrArg Subtype.val hq
    rcases hp with hp | hp
    · exact hn.1 (hq'.trans hp)
    · exact hn.2 (hq'.trans hp)
  · intro p hp'
    have hne : p.1 ≠ p0.1 := fun h => hp' (Subtype.ext h)
    obtain ⟨h', hh'⟩ := (hmem p.1).mpr (hother p.1 p.2 hne)
    exact ⟨⟨h', ((hR2 h').2.1).trans (hh' ▸ p.2)⟩, Subtype.ext hh'⟩

theorem labSplit : LabSplit := by
  intro H H' _ _ Γ Γ' i a c c' φ φ' hR ha
  refine labSplit_of Γ Γ' i a c c' φ φ' hR ⟨a, ha⟩ (Or.inl rfl) fun h hh hne => ⟨hne, ?_⟩
  intro e
  rw [e, isOut_edgeInv_of_true Γ ha] at hh
  exact absurd hh (by decide)

theorem labSplitInv : LabSplitInv := by
  intro H H' _ _ Γ Γ' i a c c' φ φ' hR ha
  refine labSplit_of Γ Γ' i a c c' φ φ' hR ⟨Γ.edgeInv a, ha⟩ (Or.inr rfl)
    fun h hh hne => ⟨?_, hne⟩
  intro e
  rw [e, isOut_eq_false_of_edgeInv Γ ha] at hh
  exact absurd hh (by decide)

theorem m1Props : M1Props :=
  ⟨legCovEqCol, dartsCovEq, couponEntryEq, legObjRemoval, legLabRestrict, labSplit, labSplitInv,
    legCapTrue, legCapFalse, dartsIdxAppend, dartsIdxRestrict⟩

end MatVecM1

section MatVecM2

open Function Canon.Models.MatVecStateSum

variable {H : Type} [Finite H] (Γ : SphericalGraph H)

theorem dartsFrom_eq_orbitList (s : H) : dartsFrom Γ s = orbitList Γ.rotation s :=
  (orbitList_perm Γ.rotation s).symm

theorem rotation_periodic (s : H) : s ∈ periodicPts Γ.rotation :=
  Γ.rotation.injective.mem_periodicPts s

theorem nodup_dartsFrom (s : H) : (dartsFrom Γ s).Nodup := by
  rw [dartsFrom_eq_orbitList]
  exact nodup_orbitList _ s

theorem mem_dartsFrom {s h : H} : h ∈ dartsFrom Γ s ↔ Γ.rotation.SameCycle s h := by
  rw [dartsFrom_eq_orbitList]
  exact mem_orbitList_perm

theorem length_dartsFrom (s : H) : (dartsFrom Γ s).length = minimalPeriod Γ.rotation s := by
  rw [dartsFrom_eq_orbitList, length_orbitList]

theorem dartsFrom_eq_cons (s : H) : dartsFrom Γ s = s :: (dartsFrom Γ s).tail := by
  rw [dartsFrom_eq_orbitList, orbitList_eq_cons (rotation_periodic Γ s), List.tail_cons]

theorem dartsFrom_rotation (s : H) : dartsFrom Γ (Γ.rotation s) = (dartsFrom Γ s).rotate 1 := by
  rw [dartsFrom_eq_orbitList, dartsFrom_eq_orbitList]
  exact orbitList_apply (rotation_periodic Γ s)

theorem dartsFrom_eq_concat (s : H) :
    dartsFrom Γ s = (dartsFrom Γ s).dropLast ++ [Γ.rotation.symm s] := by
  have e := orbitList_apply_eq_concat (rotation_periodic Γ (Γ.rotation.symm s))
  rw [Equiv.apply_symm_apply] at e
  rw [dartsFrom_eq_orbitList, e, List.dropLast_concat]

theorem dartsFrom_symm (s : H) :
    dartsFrom Γ (Γ.rotation.symm s) = Γ.rotation.symm s :: (dartsFrom Γ s).dropLast := by
  have e := orbitList_apply_eq_concat (rotation_periodic Γ (Γ.rotation.symm s))
  rw [Equiv.apply_symm_apply] at e
  rw [dartsFrom_eq_orbitList, dartsFrom_eq_orbitList, e, List.dropLast_concat,
    orbitList_eq_cons (rotation_periodic Γ _), Equiv.apply_symm_apply]

theorem edgeColor_edgeInv {C : Type u} (color : H → C) (h : H) :
    Γ.edgeColor color (Γ.edgeInv h) = Γ.edgeColor color h := by
  unfold edgeColor
  rw [Γ.isOut_edgeInv, Γ.edgeInv_edgeInv]
  cases Γ.isOut h <;> rfl

section colors

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

theorem signedColors_map (color : H → C) (s : H) :
    Γ.signedColors color s =
      (dartsFrom Γ s).map fun d => signedObj (Γ.edgeColor color d) (Γ.isOut d) := by
  rw [signedColors, dartsFrom, List.map_map]
  rfl

theorem signedColors_symm (color : H → C) (s : H) :
    Γ.signedColors color (Γ.rotation.symm s) =
      signedObj (Γ.edgeColor color (Γ.rotation.symm s)) (Γ.isOut (Γ.rotation.symm s)) ::
        (Γ.signedColors color s).dropLast := by
  rw [signedColors_map, signedColors_map, dartsFrom_symm, List.map_cons, List.map_dropLast]

theorem signedColors_eq_concat (color : H → C) (s : H) :
    Γ.signedColors color s = (Γ.signedColors color s).dropLast ++
      [signedObj (Γ.edgeColor color (Γ.rotation.symm s)) (Γ.isOut (Γ.rotation.symm s))] := by
  rw [signedColors_map, dartsFrom_eq_concat, List.map_append, List.map_singleton,
    List.dropLast_concat]

theorem signedColors_rotate (color : H → C) (s : H) {l : List C} {B : C}
    (e : Γ.signedColors color s = l ++ [B]) :
    Γ.signedColors color (Γ.rotation.symm s) = B :: l := by
  have h := (signedColors_eq_concat Γ color s).symm.trans e
  rw [e, List.dropLast_concat] at h
  obtain ⟨-, hB⟩ := List.append_inj' h rfl
  rw [signedColors_symm, e, List.dropLast_concat, List.singleton_inj.mp hB]

end colors

section removal

variable {H' : Type} [Finite H'] (Γ' : SphericalGraph H') (i : H' → H) (a : H)

theorem skip_eq_rotation {x : H} (h1 : Γ.rotation x ≠ a) (h2 : Γ.rotation x ≠ Γ.edgeInv a) :
    Γ.skip a x = Γ.rotation x := by
  unfold SphericalGraph.skip
  rw [if_neg h1, if_neg h2]

open scoped Classical in
theorem skip_of_rotation_eq {x : H} (h : Γ.rotation x = a) :
    Γ.skip a x = if Γ.rotation (Γ.edgeInv a) = Γ.edgeInv a then Γ.rotation a
      else Γ.rotation (Γ.edgeInv a) := by
  unfold SphericalGraph.skip
  rw [if_pos h]

open scoped Classical in
theorem skip_of_rotation_eq_edgeInv {x : H} (h : Γ.rotation x = Γ.edgeInv a) :
    Γ.skip a x = if Γ.rotation a = a then Γ.rotation (Γ.edgeInv a) else Γ.rotation a := by
  unfold SphericalGraph.skip
  rw [if_neg (by rw [h]; exact Γ.edgeInv_ne a), if_pos h]

theorem rotation_iterate_rotation (z : H) (j : ℕ) :
    Γ.rotation ((⇑Γ.rotation)^[j] (Γ.rotation z)) = (⇑Γ.rotation)^[j + 2] z := by
  rw [← Function.iterate_succ_apply' (f := ⇑Γ.rotation), ← Function.iterate_succ_apply]

theorem sameCycle_iterate (z : H) (j : ℕ) : Γ.rotation.SameCycle z ((⇑Γ.rotation)^[j] z) :=
  ⟨j, by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩

theorem skip_walk (z : H) (hz : ∀ j, 0 < j → j < minimalPeriod Γ.rotation z →
      (⇑Γ.rotation)^[j] z ≠ a ∧ (⇑Γ.rotation)^[j] z ≠ Γ.edgeInv a) :
    iterList (Γ.skip a) (Γ.rotation z) (minimalPeriod Γ.rotation z - 1) =
      iterList Γ.rotation (Γ.rotation z) (minimalPeriod Γ.rotation z - 1) ∧
    (2 ≤ minimalPeriod Γ.rotation z → ∃ x, Γ.rotation x = z ∧
      (Γ.skip a)^[minimalPeriod Γ.rotation z - 1] (Γ.rotation z) = Γ.skip a x) := by
  have hag : ∀ j, j + 1 < minimalPeriod Γ.rotation z - 1 →
      Γ.skip a ((⇑Γ.rotation)^[j] (Γ.rotation z)) =
        Γ.rotation ((⇑Γ.rotation)^[j] (Γ.rotation z)) := by
    intro j hj
    obtain ⟨h1, h2⟩ := hz (j + 2) (by omega) (by omega)
    rw [← rotation_iterate_rotation] at h1 h2
    exact skip_eq_rotation Γ a h1 h2
  refine ⟨iterList_congr hag, fun h2 => ⟨(⇑Γ.rotation)^[minimalPeriod Γ.rotation z - 2]
    (Γ.rotation z), ?_, ?_⟩⟩
  · rw [rotation_iterate_rotation, Nat.sub_add_cancel h2, iterate_minimalPeriod]
  · have e : minimalPeriod Γ.rotation z - 1 = minimalPeriod Γ.rotation z - 2 + 1 := by omega
    rw [e]
    exact iterate_eq_of_agree_last fun j hj => hag j (by omega)

theorem far_a (hnc : ¬ Γ.rotation.SameCycle a (Γ.edgeInv a)) :
    ∀ j, 0 < j → j < minimalPeriod Γ.rotation a →
      (⇑Γ.rotation)^[j] a ≠ a ∧ (⇑Γ.rotation)^[j] a ≠ Γ.edgeInv a := by
  intro j hj hjp
  refine ⟨not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.pos_iff_ne_zero.mp hj) hjp,
    fun e => hnc ?_⟩
  have := sameCycle_iterate Γ a j
  rw [e] at this
  exact this

theorem far_b (hnc : ¬ Γ.rotation.SameCycle a (Γ.edgeInv a)) :
    ∀ j, 0 < j → j < minimalPeriod Γ.rotation (Γ.edgeInv a) →
      (⇑Γ.rotation)^[j] (Γ.edgeInv a) ≠ a ∧
        (⇑Γ.rotation)^[j] (Γ.edgeInv a) ≠ Γ.edgeInv a := by
  intro j hj hjp
  refine ⟨fun e => hnc ?_,
    not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.pos_iff_ne_zero.mp hj) hjp⟩
  have := sameCycle_iterate Γ (Γ.edgeInv a) j
  rw [e] at this
  exact this.symm

theorem dartsFrom_of_removal (hi : Injective i)
    (hrot : ∀ h, i (Γ'.rotation h) = Γ.skip a (i h)) (h' : H')
    (ha : ¬ Γ.rotation.SameCycle (i h') a) (hb : ¬ Γ.rotation.SameCycle (i h') (Γ.edgeInv a)) :
    (dartsFrom Γ' h').map i = dartsFrom Γ (i h') := by
  rw [dartsFrom_eq_orbitList, dartsFrom_eq_orbitList, map_orbitList hi hrot]
  refine orbitList_congr (rotation_periodic Γ _) fun y hy => ?_
  have hy' : Γ.rotation.SameCycle (i h') (Γ.rotation y) :=
    Equiv.Perm.sameCycle_apply_right.mpr (mem_orbitList_perm.mp hy)
  refine skip_eq_rotation Γ a (fun e => ha ?_) (fun e => hb ?_)
  · rw [e] at hy'
    exact hy'
  · rw [e] at hy'
    exact hy'

open scoped Classical in
theorem dartsFrom_merge (hi : Injective i) (hrange : Set.range i = {a, Γ.edgeInv a}ᶜ)
    (hrot : ∀ h, i (Γ'.rotation h) = Γ.skip a (i h))
    (hnc : ¬ Γ.rotation.SameCycle a (Γ.edgeInv a)) (s' : H')
    (hs' : i s' = if Γ.rotation a = a then Γ.rotation (Γ.edgeInv a) else Γ.rotation a) :
    (dartsFrom Γ' s').map i =
      (dartsFrom Γ (Γ.rotation a)).dropLast ++ (dartsFrom Γ (Γ.edgeInv a)).tail := by
  have hpa := minimalPeriod_pos_of_mem_periodicPts (rotation_periodic Γ a)
  have hpb := minimalPeriod_pos_of_mem_periodicPts (rotation_periodic Γ (Γ.edgeInv a))
  obtain ⟨hA1, hA2⟩ := skip_walk Γ a a (far_a Γ a hnc)
  obtain ⟨hB1, hB2⟩ := skip_walk Γ a (Γ.edgeInv a) (far_b Γ a hnc)
  rw [dartsFrom_eq_orbitList, map_orbitList hi hrot, dartsFrom_eq_orbitList, dropLast_orbitList,
    minimalPeriod_apply (rotation_periodic Γ a), dartsFrom_eq_orbitList, tail_orbitList]
  have hnd : (iterList Γ.rotation (Γ.rotation a) (minimalPeriod Γ.rotation a - 1) ++
      iterList Γ.rotation (Γ.rotation (Γ.edgeInv a))
        (minimalPeriod Γ.rotation (Γ.edgeInv a) - 1)).Nodup := by
    refine List.nodup_append.mpr ⟨nodup_iterList ?_, nodup_iterList ?_, ?_⟩
    · rw [minimalPeriod_apply (rotation_periodic Γ a)]
      omega
    · rw [minimalPeriod_apply (rotation_periodic Γ _)]
      omega
    · intro x hx y hy hxy
      have h1 := Equiv.Perm.sameCycle_apply_left.mp (sameCycle_of_mem_iterList hx)
      have h2 := Equiv.Perm.sameCycle_apply_left.mp (sameCycle_of_mem_iterList hy)
      rw [hxy] at h1
      exact hnc (h1.trans h2.symm)
  have hfix : ∀ z : H, minimalPeriod Γ.rotation z = 1 → Γ.rotation z = z := fun z h =>
    minimalPeriod_eq_one_iff_isFixedPt.mp h
  have hnfix : ∀ z : H, 2 ≤ minimalPeriod Γ.rotation z → Γ.rotation z ≠ z := fun z h e => by
    have := minimalPeriod_eq_one_iff_isFixedPt.mpr e
    omega
  rcases Nat.lt_or_ge 1 (minimalPeriod Γ.rotation a) with hp | hp <;>
    rcases Nat.lt_or_ge 1 (minimalPeriod Γ.rotation (Γ.edgeInv a)) with hq | hq
  ·
    rw [hs', if_neg (hnfix a hp)]
    obtain ⟨x, hx, ex⟩ := hA2 hp
    obtain ⟨y, hy, ey⟩ := hB2 hq
    refine orbitList_splice hA1 ?_ hB1 ?_ (by omega) hnd
    · rw [ex, skip_of_rotation_eq Γ a hx, if_neg (hnfix _ hq)]
    · rw [ey, skip_of_rotation_eq_edgeInv Γ a hy, if_neg (hnfix a hp)]
  ·
    have hq1 : minimalPeriod Γ.rotation (Γ.edgeInv a) = 1 := by omega
    rw [hs', if_neg (hnfix a hp), hq1, Nat.sub_self, iterList_zero, List.append_nil]
    obtain ⟨x, hx, ex⟩ := hA2 hp
    have e := orbitList_splice (L₂ := []) hA1 (w := Γ.rotation a) ?_ (iterList_zero _ _)
      rfl (by omega) (by rw [hq1, Nat.sub_self, iterList_zero] at hnd; exact hnd)
    · rw [e, List.append_nil]
    · rw [ex, skip_of_rotation_eq Γ a hx, if_pos (hfix _ hq1)]
  ·
    have hp1 : minimalPeriod Γ.rotation a = 1 := by omega
    rw [hs', if_pos (hfix a hp1), hp1, Nat.sub_self, iterList_zero, List.nil_append]
    obtain ⟨y, hy, ey⟩ := hB2 hq
    have e := orbitList_splice (L₁ := []) (m := 0) (u := Γ.rotation (Γ.edgeInv a))
      (iterList_zero _ _) rfl hB1 ?_ (by omega)
      (by rw [hp1, Nat.sub_self, iterList_zero] at hnd; exact hnd)
    · rw [e, List.nil_append]
    · rw [Function.iterate_zero_apply, ey, skip_of_rotation_eq_edgeInv Γ a hy,
        if_pos (hfix a hp1)]
  ·
    exfalso
    have hp1 : minimalPeriod Γ.rotation a = 1 := by omega
    have hq1 : minimalPeriod Γ.rotation (Γ.edgeInv a) = 1 := by omega
    rw [if_pos (hfix a hp1), hfix _ hq1] at hs'
    have hr : i s' ∈ Set.range i := ⟨s', rfl⟩
    rw [hrange, hs'] at hr
    exact hr (Or.inr rfl)

theorem dartsFrom_loop (hi : Injective i) (hrot : ∀ h, i (Γ'.rotation h) = Γ.skip a (i h))
    (hra : Γ.rotation a = Γ.edgeInv a) (hrb : Γ.rotation (Γ.edgeInv a) ≠ a) (s' : H')
    (hs' : i s' = Γ.rotation (Γ.edgeInv a)) :
    dartsFrom Γ (Γ.rotation (Γ.edgeInv a)) = (dartsFrom Γ' s').map i ++ [a, Γ.edgeInv a] := by
  have hne : Γ.edgeInv a ≠ a := Γ.edgeInv_ne a
  have hper := rotation_periodic Γ a
  have hu : Γ.rotation (Γ.edgeInv a) = (⇑Γ.rotation)^[2] a := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hra]
  have hr0 := minimalPeriod_pos_of_mem_periodicPts hper
  have hr1 : minimalPeriod Γ.rotation a ≠ 1 := fun e =>
    hne ((minimalPeriod_eq_one_iff_isFixedPt.mp e).symm.trans hra).symm
  have hr2 : minimalPeriod Γ.rotation a ≠ 2 := fun e => by
    have := iterate_minimalPeriod (f := ⇑Γ.rotation) (x := a)
    rw [e, ← hu] at this
    exact hrb this
  have hr3 : 3 ≤ minimalPeriod Γ.rotation a := by omega
  have hpu : minimalPeriod Γ.rotation (Γ.rotation (Γ.edgeInv a)) = minimalPeriod Γ.rotation a := by
    rw [hu, minimalPeriod_apply_iterate hper]
  have hend : (⇑Γ.rotation)^[minimalPeriod Γ.rotation a - 2] (Γ.rotation (Γ.edgeInv a)) = a := by
    rw [hu, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : 2 ≤ _),
      iterate_minimalPeriod]
  have hag : ∀ j, j + 1 < minimalPeriod Γ.rotation a - 2 →
      Γ.skip a ((⇑Γ.rotation)^[j] (Γ.rotation (Γ.edgeInv a))) =
        Γ.rotation ((⇑Γ.rotation)^[j] (Γ.rotation (Γ.edgeInv a))) := by
    intro j hj
    have e : Γ.rotation ((⇑Γ.rotation)^[j] (Γ.rotation (Γ.edgeInv a))) =
        (⇑Γ.rotation)^[j + 3] a := by
      rw [hu, ← Function.iterate_add_apply, ← Function.iterate_succ_apply' (f := ⇑Γ.rotation)]
    refine skip_eq_rotation Γ a (by
      rw [e]
      exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) (by omega)) ?_
    rw [e, ← hra]
    intro e'
    have e1 : Γ.rotation a = (⇑Γ.rotation)^[1] a := rfl
    rw [e1] at e'
    have := (iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega) (by omega)).mp e'
    omega
  have hlast : (Γ.skip a)^[minimalPeriod Γ.rotation a - 2] (Γ.rotation (Γ.edgeInv a)) =
      Γ.rotation (Γ.edgeInv a) := by
    have e : minimalPeriod Γ.rotation a - 2 = minimalPeriod Γ.rotation a - 3 + 1 := by omega
    rw [e, iterate_eq_of_agree_last fun j hj => hag j (by omega)]
    have hx : Γ.rotation ((⇑Γ.rotation)^[minimalPeriod Γ.rotation a - 3]
        (Γ.rotation (Γ.edgeInv a))) = a := by
      rw [← Function.iterate_succ_apply' (f := ⇑Γ.rotation),
        show (minimalPeriod Γ.rotation a - 3).succ = minimalPeriod Γ.rotation a - 2 by omega, hend]
    rw [skip_of_rotation_eq Γ a hx, if_neg fun e' : Γ.rotation (Γ.edgeInv a) = Γ.edgeInv a =>
      hne (Γ.rotation.injective (e'.trans hra.symm))]
  have hmerge : (dartsFrom Γ' s').map i =
      iterList Γ.rotation (Γ.rotation (Γ.edgeInv a)) (minimalPeriod Γ.rotation a - 2) := by
    rw [dartsFrom_eq_orbitList, map_orbitList hi hrot, hs']
    have e := orbitList_splice (L₂ := []) (n := 0) (iterList_congr hag) hlast (iterList_zero _ _)
      rfl (by omega) (by rw [List.append_nil]; exact nodup_iterList (by omega))
    rw [e, List.append_nil]
  rw [hmerge, dartsFrom_eq_orbitList, orbitList_def, hpu]
  have e : minimalPeriod Γ.rotation a = minimalPeriod Γ.rotation a - 2 + 2 := by omega
  rw [e, iterList_add, Nat.add_sub_cancel, hend, iterList_succ, iterList_succ, iterList_zero, hra]

end removal

theorem dartsFrom_flower (a : H) (hra : Γ.rotation a = Γ.edgeInv a)
    (hrb : Γ.rotation (Γ.edgeInv a) = a) : dartsFrom Γ a = [a, Γ.edgeInv a] := by
  have e2 : iterList Γ.rotation a 2 = [a, Γ.edgeInv a] := by
    rw [iterList_succ, iterList_succ, iterList_zero, hra]
  have hback : (⇑Γ.rotation)^[2] a = a := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hra, hrb]
  have hnd : (iterList Γ.rotation a 2).Nodup := by
    rw [e2]
    exact List.nodup_cons.mpr ⟨fun h => (Γ.edgeInv_ne a) (List.mem_singleton.mp h).symm,
      List.nodup_singleton _⟩
  rw [dartsFrom_eq_orbitList, orbitList_eq_iterList (by omega) hback hnd, e2]

theorem dartsFrom_single (a : H) (hra : Γ.rotation a = a) : dartsFrom Γ a = [a] := by
  have hback : (⇑Γ.rotation)^[1] a = a := by rw [Function.iterate_one, hra]
  rw [dartsFrom_eq_orbitList,
    orbitList_eq_iterList (by omega) hback (nodup_iterList (IsPeriodicPt.minimalPeriod_pos
      (by omega) hback)), iterList_succ, iterList_zero]

section colorsRemoval

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
variable {H' : Type} [Finite H'] (Γ' : SphericalGraph H') (i : H' → H) (a : H)

theorem leg_of_removal {c : Γ.Coloring C} {c' : Γ'.Coloring C} {φ : Γ.Coupons c}
    {φ' : Γ'.Coupons c'} (hR : Γ.IsEdgeRemoval Γ' i a φ φ') (h : H') :
    signedObj (Γ'.edgeColor c'.color h) (Γ'.isOut h) =
      signedObj (Γ.edgeColor c.color (i h)) (Γ.isOut (i h)) := by
  obtain ⟨-, -, hcol, hR⟩ := hR
  obtain ⟨he, ho, -⟩ := hR h
  unfold edgeColor
  rw [hcol, ho, Function.comp_apply, Function.comp_apply, he]

theorem signedColors_of_map {c : Γ.Coloring C} {c' : Γ'.Coloring C} {φ : Γ.Coupons c}
    {φ' : Γ'.Coupons c'} (hR : Γ.IsEdgeRemoval Γ' i a φ φ') (s' : H') :
    Γ'.signedColors c'.color s' = ((dartsFrom Γ' s').map i).map
      fun d => signedObj (Γ.edgeColor c.color d) (Γ.isOut d) := by
  rw [signedColors_map, List.map_map]
  exact List.map_congr_left fun h _ => leg_of_removal Γ Γ' i a hR h

theorem signedColors_of_removal {c : Γ.Coloring C} {c' : Γ'.Coloring C} {φ : Γ.Coupons c}
    {φ' : Γ'.Coupons c'} (hR : Γ.IsEdgeRemoval Γ' i a φ φ') (h' : H')
    (ha : ¬ Γ.rotation.SameCycle (i h') a) (hb : ¬ Γ.rotation.SameCycle (i h') (Γ.edgeInv a)) :
    Γ'.signedColors c'.color h' = Γ.signedColors c.color (i h') := by
  rw [signedColors_of_map Γ Γ' i a hR, dartsFrom_of_removal Γ Γ' i a hR.1
    (fun h => (hR.2.2.2 h).2.2.1) h' ha hb, signedColors_map]

open scoped Classical in
theorem signedColors_merge {c : Γ.Coloring C} {c' : Γ'.Coloring C} {φ : Γ.Coupons c}
    {φ' : Γ'.Coupons c'} (hR : Γ.IsEdgeRemoval Γ' i a φ φ')
    (hnc : ¬ Γ.rotation.SameCycle a (Γ.edgeInv a)) (s' : H')
    (hs' : i s' = if Γ.rotation a = a then Γ.rotation (Γ.edgeInv a) else Γ.rotation a) :
    Γ'.signedColors c'.color s' = (Γ.signedColors c.color (Γ.rotation a)).dropLast ++
      (Γ.signedColors c.color (Γ.edgeInv a)).tail := by
  rw [signedColors_of_map Γ Γ' i a hR, dartsFrom_merge Γ Γ' i a hR.1 hR.2.1
    (fun h => (hR.2.2.2 h).2.2.1) hnc s' hs', signedColors_map, signedColors_map, List.map_append,
    List.map_dropLast, List.map_tail]

theorem signedColors_loop {c : Γ.Coloring C} {c' : Γ'.Coloring C} {φ : Γ.Coupons c}
    {φ' : Γ'.Coupons c'} (hR : Γ.IsEdgeRemoval Γ' i a φ φ')
    (hra : Γ.rotation a = Γ.edgeInv a) (hrb : Γ.rotation (Γ.edgeInv a) ≠ a) (s' : H')
    (hs' : i s' = Γ.rotation (Γ.edgeInv a)) :
    Γ.signedColors c.color (Γ.rotation (Γ.edgeInv a)) = Γ'.signedColors c'.color s' ++
      [signedObj (Γ.edgeColor c.color a) (Γ.isOut a),
        signedObj (Γ.edgeColor c.color a) !(Γ.isOut a)] := by
  rw [signedColors_of_map Γ Γ' i a hR, signedColors_map, dartsFrom_loop Γ Γ' i a hR.1
    (fun h => (hR.2.2.2 h).2.2.1) hra hrb s' hs', List.map_append, List.map_cons,
    List.map_singleton, edgeColor_edgeInv, Γ.isOut_edgeInv]

open scoped Classical in
theorem signedColors_contract {c : Γ.Coloring C} {c' : Γ'.Coloring C} {φ : Γ.Coupons c}
    {φ' : Γ'.Coupons c'} (hR : Γ.IsEdgeRemoval Γ' i a φ φ')
    (hnc : ¬ Γ.rotation.SameCycle a (Γ.edgeInv a)) (s' : H')
    (hs' : i s' = if Γ.rotation a = a then Γ.rotation (Γ.edgeInv a) else Γ.rotation a)
    {V W : List C} {X : C} (eu : Γ.signedColors c.color (Γ.rotation a) = V ++ [X])
    (ev : Γ.signedColors c.color (Γ.edgeInv a) = (ᘁX : C) :: W) :
    Γ'.signedColors c'.color s' = V ++ W := by
  rw [signedColors_merge Γ Γ' i a hR hnc s' hs', eu, ev, List.dropLast_concat, List.tail_cons]

theorem signedColors_loop_eq {c : Γ.Coloring C} {c' : Γ'.Coloring C} {φ : Γ.Coupons c}
    {φ' : Γ'.Coupons c'} (hR : Γ.IsEdgeRemoval Γ' i a φ φ')
    (hra : Γ.rotation a = Γ.edgeInv a) (hrb : Γ.rotation (Γ.edgeInv a) ≠ a) (s' : H')
    (hs' : i s' = Γ.rotation (Γ.edgeInv a)) {V : List C}
    (e : Γ.signedColors c.color (Γ.rotation (Γ.edgeInv a)) =
      V ++ [signedObj (Γ.edgeColor c.color a) (Γ.isOut a),
        signedObj (Γ.edgeColor c.color a) !(Γ.isOut a)]) :
    Γ'.signedColors c'.color s' = V :=
  List.append_cancel_right ((signedColors_loop Γ Γ' i a hR hra hrb s' hs').symm.trans e)

end colorsRemoval

section colorsBase

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

theorem signedColors_flower (color : H → C) (a : H) (hra : Γ.rotation a = Γ.edgeInv a)
    (hrb : Γ.rotation (Γ.edgeInv a) = a) :
    Γ.signedColors color a = [signedObj (Γ.edgeColor color a) (Γ.isOut a),
      signedObj (Γ.edgeColor color a) !(Γ.isOut a)] := by
  rw [signedColors_map, dartsFrom_flower Γ a hra hrb, List.map_cons, List.map_singleton,
    edgeColor_edgeInv, Γ.isOut_edgeInv]

theorem signedColors_single (color : H → C) (a : H) (hra : Γ.rotation a = a) :
    Γ.signedColors color a = [signedObj (Γ.edgeColor color a) (Γ.isOut a)] := by
  rw [signedColors_map, dartsFrom_single Γ a hra, List.map_singleton]

end colorsBase

end MatVecM2

section MatVecM3a

open CategoryTheory MonoidalCategory SphericalGraph
open scoped Canon.Models.MatVec
open Canon.Models.MatVecStateSum Canon.Models.MatVec

section factor

variable {H : Type} [Finite H] (Γ : SphericalGraph H) (c : Γ.Coloring MV)

open scoped Classical in
def couponFactor (φ : Γ.Coupons c) (σ : Lab Γ c) (s : H) : ℚ :=
  if hs : c.isStart s = true then couponEntry Γ c σ s (φ s hs) else 1

theorem stateSum_eq (φ : Γ.Coupons c) :
    stateSum Γ c φ = ∑ᶠ σ : Lab Γ c, ∏ᶠ s : H, couponFactor Γ c φ σ s := rfl

instance lab_finite : Finite (Lab Γ c) :=
  inferInstanceAs (Finite (∀ h : {h : H // Γ.isOut h = true}, (c.color h.1).I))

theorem couponFactor_of_unique {c : Γ.Coloring MV} (φ : Γ.Coupons c) (σ : Lab Γ c) {s x : H}
    (hs : c.isStart s = true) (hx : Γ.rotation.SameCycle x s) (hne : x ≠ s) :
    couponFactor Γ c φ σ x = 1 :=
  dif_neg fun hx' => hne (c.start_unique x s hx' hs hx)

theorem length_signedColors' (color : H → MV) (h : H) :
    (Γ.signedColors color h).length = Function.minimalPeriod Γ.rotation h := by
  simp only [SphericalGraph.signedColors, List.length_map, List.length_range]

theorem dartsFrom_of_fixed (d : H) (hd : Γ.rotation d = d) : dartsFrom Γ d = [d] := by
  rw [dartsFrom, Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hd]
  show [(Γ.rotation ^ 0) d] = [d]
  rw [pow_zero]
  rfl

theorem dartsFrom_of_two (d : H) (hd : Function.minimalPeriod Γ.rotation d = 2) :
    dartsFrom Γ d = [d, Γ.rotation d] := by
  rw [dartsFrom, hd]
  show [(Γ.rotation ^ 0) d, (Γ.rotation ^ 1) d] = _
  rw [pow_zero, pow_one]
  rfl

end factor

def RestEq : Prop :=
  ∀ {H H' : Type} [Finite H] [Finite H'] (Γ : SphericalGraph H) (Γ' : SphericalGraph H')
    (i : H' → H) (a : H) (c : Γ.Coloring MV) (c' : Γ'.Coloring MV) (φ : Γ.Coupons c)
    (φ' : Γ'.Coupons c') (hR : Γ.IsEdgeRemoval Γ' i a φ φ') (σ : Lab Γ c),
    ∏ᶠ h' ∈ (i ⁻¹' TrivRT.vertexPair Γ a)ᶜ,
        couponFactor Γ' c' φ' (labRestrict Γ c hR.2.2.1 (fun h => (hR.2.2.2 h).2.1) σ) h' =
      ∏ᶠ h ∈ (TrivRT.vertexPair Γ a)ᶜ, couponFactor Γ c φ σ h

theorem couponFactor_restrict (hE : EntryEqToHom) (hC : CouponEntryEq) (hL : LegObjRemoval)
    (hD : DartsIdxRestrict) (hM : DartsFromRemoval) {H H' : Type} [Finite H] [Finite H']
    (Γ : SphericalGraph H) (Γ' : SphericalGraph H') (i : H' → H) (a : H) (c : Γ.Coloring MV)
    (c' : Γ'.Coloring MV) (φ : Γ.Coupons c) (φ' : Γ'.Coupons c')
    (hR : Γ.IsEdgeRemoval Γ' i a φ φ') (σ : Lab Γ c) (h' : H')
    (ha : ¬ Γ.rotation.SameCycle (i h') a) (hb : ¬ Γ.rotation.SameCycle (i h') (Γ.edgeInv a)) :
    couponFactor Γ' c' φ' (labRestrict Γ c hR.2.2.1 (fun h => (hR.2.2.2 h).2.1) σ) h' =
      couponFactor Γ c φ σ (i h') := by
  obtain ⟨hst, hφ⟩ := (hR.2.2.2 h').2.2.2 ha hb
  have hds := hM Γ Γ' i a φ φ' hR h' ha hb
  have e : Γ'.signedColors c'.color h' = Γ.signedColors c.color (i h') := by
    rw [signedColors_eq, signedColors_eq, ← hds, List.map_map]
    exact List.map_congr_left fun d _ => hL Γ Γ' i a c c' φ φ' hR d
  unfold couponFactor
  by_cases hs : c.isStart (i h') = true
  · rw [dif_pos (hst.trans hs), dif_pos hs, ← hφ (hst.trans hs) hs e, hC, hC, hE _ _ e]
    refine congrArg (entry (φ' h' (hst.trans hs))) (eq_of_heq ?_)
    refine (cast_heq _ _).trans ?_
    refine HEq.trans ?_ ((cast_heq _ _).trans (cast_heq _ _)).symm
    exact (hD Γ Γ' i a c c' φ φ' hR σ _).trans (heq_apply (dartsIdx Γ c σ) hds)
  · rw [dif_neg hs, dif_neg (hst ▸ hs)]

theorem restEq_of (hE : EntryEqToHom) (hC : CouponEntryEq) (hL : LegObjRemoval)
    (hD : DartsIdxRestrict) (hM : DartsFromRemoval) : RestEq := by
  intro H H' _ _ Γ Γ' i a c c' φ φ' hR σ
  obtain ⟨hi, hrange, -, -⟩ := id hR
  have himg : i '' (i ⁻¹' TrivRT.vertexPair Γ a)ᶜ = (TrivRT.vertexPair Γ a)ᶜ := by
    rw [← Set.preimage_compl, Set.image_preimage_eq_inter_range, hrange]
    apply Set.inter_eq_left.mpr
    intro x hx hx2
    rcases hx2 with rfl | rfl
    · exact hx (Or.inl (Equiv.Perm.SameCycle.refl _ _))
    · exact hx (Or.inr (Equiv.Perm.SameCycle.refl _ _))
  rw [← himg, finprod_mem_image hi.injOn]
  apply finprod_mem_congr rfl
  intro h' hh'
  simp only [Set.mem_compl_iff, Set.mem_preimage, TrivRT.vertexPair, Set.mem_ofPred_eq,
    not_or] at hh'
  exact couponFactor_restrict hE hC hL hD hM Γ Γ' i a c c' φ φ' hR σ h' hh'.1 hh'.2

theorem finprod_factor_split (hRest : RestEq) {H H' : Type} [Finite H] [Finite H']
    (Γ : SphericalGraph H) (Γ' : SphericalGraph H') (i : H' → H) (a : H) (c : Γ.Coloring MV)
    (c' : Γ'.Coloring MV) (φ : Γ.Coupons c) (φ' : Γ'.Coupons c')
    (hR : Γ.IsEdgeRemoval Γ' i a φ φ') (σ : Lab Γ c) (t : Set H)
    (ht : t ⊆ TrivRT.vertexPair Γ a)
    (h1 : ∀ x ∈ TrivRT.vertexPair Γ a, x ∉ t → couponFactor Γ c φ σ x = 1)
    (hempty : ∀ h' : H', i h' ∉ TrivRT.vertexPair Γ a) :
    ∏ᶠ s, couponFactor Γ c φ σ s = (∏ᶠ s ∈ t, couponFactor Γ c φ σ s) *
      ∏ᶠ h', couponFactor Γ' c' φ' (labRestrict Γ c hR.2.2.1 (fun h => (hR.2.2.2 h).2.1) σ) h' := by
  rw [TrivRT.finprod_split (couponFactor Γ c φ σ) (TrivRT.vertexPair Γ a),
    TrivRT.finprod_split (couponFactor Γ' c' φ' _) (i ⁻¹' TrivRT.vertexPair Γ a),
    hRest Γ Γ' i a c c' φ φ' hR σ,
    finprod_mem_eq_one_of_forall_eq_one (s := i ⁻¹' TrivRT.vertexPair Γ a)
      (fun x hx => absurd hx (hempty x)), one_mul,
    TrivRT.finprod_mem_of_support _ _ t ht h1]

theorem stateSum_split {H H' : Type} [Finite H] [Finite H'] (Γ : SphericalGraph H)
    (Γ' : SphericalGraph H') (i : H' → H) (a : H) (c : Γ.Coloring MV) (c' : Γ'.Coloring MV)
    (φ : Γ.Coupons c) (φ' : Γ'.Coupons c') (hR : Γ.IsEdgeRemoval Γ' i a φ φ')
    (p0 : {h : H // Γ.isOut h = true})
    (hbij : Function.Bijective fun σ : Lab Γ c =>
      (labRestrict Γ c hR.2.2.1 (fun h => (hR.2.2.2 h).2.1) σ, σ p0))
    (G : (c.color p0.1).I → ℚ)
    (hF : ∀ σ : Lab Γ c, ∏ᶠ s, couponFactor Γ c φ σ s = G (σ p0) *
      ∏ᶠ h', couponFactor Γ' c' φ' (labRestrict Γ c hR.2.2.1 (fun h => (hR.2.2.2 h).2.1) σ) h') :
    stateSum Γ c φ = (∑ x, G x) * stateSum Γ' c' φ' := by
  have := lab_finite Γ c
  have := lab_finite Γ' c'
  let := Fintype.ofFinite (Lab Γ c)
  let := Fintype.ofFinite (Lab Γ' c')
  rw [stateSum_eq, stateSum_eq, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Fintype.sum_bijective _ hbij _
      (fun q : Lab Γ' c' × (c.color p0.1).I => G q.2 * ∏ᶠ h', couponFactor Γ' c' φ' q.1 h') hF,
    Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ' _ =>
    (Finset.sum_mul Finset.univ G (∏ᶠ s, couponFactor Γ' c' φ' σ' s)).symm

open scoped Classical in
theorem mat_legCap (h7 : LegCapTrue) (h8 : LegCapFalse) (X : MV) (b : Bool)
    (y : (signedObj X b).I) (z : (signedObj X (!b)).I) :
    mat (legCap mvPivot X b) ((y, z) : (signedObj X b ⊗ signedObj X (!b)).I) PUnit.unit =
      if HEq y z then 1 else 0 := by
  cases b
  · refine (h8 X y z).trans ?_
    by_cases hyz : y = z
    · exact (if_pos hyz).trans (if_pos (heq_of_eq hyz)).symm
    · exact (if_neg hyz).trans (if_neg fun h => hyz (eq_of_heq h)).symm
  · refine (h7 X y z).trans ?_
    by_cases hyz : y = z
    · exact (if_pos hyz).trans (if_pos (heq_of_eq hyz)).symm
    · exact (if_neg hyz).trans (if_neg fun h => hyz (eq_of_heq h)).symm

theorem signedObj_I_not (X : MV) (b : Bool) : (signedObj X b).I = (signedObj X (!b)).I := by
  cases b <;> rfl

theorem sum_legCap (h7 : LegCapTrue) (h8 : LegCapFalse) (X : MV) (b : Bool)
    (F : (signedObj X b).I → (signedObj X (!b)).I → ℚ) :
    ∑ y, ∑ z, F y z * mat (legCap mvPivot X b) ((y, z) : (signedObj X b ⊗ signedObj X (!b)).I)
      PUnit.unit = ∑ y, F y (cast (signedObj_I_not X b) y) := by
  refine Finset.sum_congr rfl fun y _ => ?_
  have hy := cast_heq (signedObj_I_not X b) y
  rw [Finset.sum_eq_single (cast (signedObj_I_not X b) y), mat_legCap h7 h8,
    if_pos hy.symm, mul_one]
  · intro z _ hz
    rw [mat_legCap h7 h8, if_neg fun h => hz (eq_of_heq (hy.trans h)).symm, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem lawFlower_of (hE : EntryEqToHom) (hS : ScalCompCap) (hC : CouponEntryEq)
    (h7 : LegCapTrue) (h8 : LegCapFalse) (hRest : RestEq) : LawFlower := by
  intro H H' _ _ Γ Γ' i a c c' φ φ' hs e hR hra hrb
  obtain ⟨hi, hrange, -, -⟩ := id hR
  have hab : Γ.rotation.SameCycle (Γ.edgeInv a) a := by
    rw [← hra]
    exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
  have hcyc : ∀ x, Γ.rotation.SameCycle x a → x = a ∨ x = Γ.edgeInv a :=
    TrivRT.cycle_induction Γ.rotation a _ (Or.inl rfl) fun y hy =>
      hy.elim (fun h => Or.inr (h ▸ hra)) (fun h => Or.inl (h ▸ hrb))
  obtain ⟨p0, hp0, hbij⟩ : ∃ p0 : {h : H // Γ.isOut h = true},
      (p0.1 = a ∨ p0.1 = Γ.edgeInv a) ∧ Function.Bijective fun σ : Lab Γ c =>
        (labRestrict Γ c hR.2.2.1 (fun h => (hR.2.2.2 h).2.1) σ, σ p0) := by
    cases hb : Γ.isOut a
    · exact ⟨⟨_, isOut_edgeInv_of_false Γ hb⟩, Or.inr rfl, labSplitInv Γ Γ' i a c c' φ φ' hR _⟩
    · exact ⟨⟨a, hb⟩, Or.inl rfl, labSplit Γ Γ' i a c c' φ φ' hR hb⟩
  have hp0' : p0.1 = Γ.edgeInv a ∨ p0.1 = Γ.edgeInv (Γ.edgeInv a) :=
    hp0.elim (fun h => Or.inr (h.trans (Γ.edgeInv_edgeInv a).symm)) Or.inl
  have hper : Function.minimalPeriod Γ.rotation a = 2 :=
    (length_signedColors' Γ c.color a).symm.trans (congrArg List.length e)
  have hda : dartsFrom Γ a = [a, Γ.edgeInv a] := by
    rw [dartsFrom_of_two Γ a hper, hra]
  have hx : (c.color p0.1).I = (legObj Γ c a).I := (legObj_I Γ c a p0 hp0).symm
  have hT := signedObj_I_not (Γ.edgeColor c.color a) (Γ.isOut a)
  let F : (legObj Γ c a).I → (signedObj (Γ.edgeColor c.color a) !(Γ.isOut a)).I → ℚ :=
    fun y z => entry (φ a hs ≫ eqToHom (congrArg tensorList e)) (y, z)
  rw [stateSum_split Γ Γ' i a c c' φ φ' hR p0 hbij (fun x => F (cast hx x) (cast hT (cast hx x)))]
  · refine congrArg (· * stateSum Γ' c' φ') ?_
    refine (Fintype.sum_equiv (Equiv.cast hx) _ (fun y => F y (cast hT y)) fun x => rfl).trans ?_
    refine ((sum_legCap h7 h8 _ _ F).symm).trans ?_
    exact ((hS _ _ _ _).symm.trans (congrArg scal (Category.assoc _ _ _)))
  · intro σ
    rw [finprod_factor_split hRest Γ Γ' i a c c' φ φ' hR σ {a}
      (Set.singleton_subset_iff.mpr (Or.inl (Equiv.Perm.SameCycle.refl _ _))),
      finprod_mem_singleton]
    · refine congrArg (· * _) ?_
      unfold couponFactor
      rw [dif_pos hs, hC]
      refine Eq.trans ?_ (hE _ _ e _ _).symm
      refine congrArg (entry (φ a hs)) (eq_of_heq ?_)
      refine (cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm)
      refine (heq_apply (dartsIdx Γ c σ) hda).trans ?_
      exact heq_pair ((legLab_heq Γ c σ a p0 hp0).trans (cast_heq _ _).symm)
        ((legLab_heq Γ c σ _ p0 hp0').trans ((cast_heq _ _).trans (cast_heq _ _)).symm)
    · intro x hx hxt
      exact couponFactor_of_unique Γ φ σ hs (hx.elim id fun h => h.trans hab) hxt
    · intro x hx
      have hr := (TrivRT.mem_range_iff Γ i a hrange _).mp ⟨x, rfl⟩
      rcases hcyc _ (hx.elim id fun h => h.trans hab) with h | h
      · exact hr.1 h
      · exact hr.2 h

theorem lawSegment_of (hE : EntryEqToHom) (hN : ScalCompositionMapNil) (hC : CouponEntryEq)
    (hRest : RestEq) : LawSegment := by
  intro H H' _ _ Γ Γ' i a c c' φ φ' X hu hv eu ev hR hout hra hrb
  obtain ⟨hi, hrange, -, -⟩ := id hR
  have hne : a ≠ Γ.edgeInv a := (Γ.edgeInv_ne a).symm
  have hcyc : ∀ x, x ∈ TrivRT.vertexPair Γ a → x = a ∨ x = Γ.edgeInv a := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (TrivRT.cycle_induction Γ.rotation a (· = a) rfl
        (fun y hy => by rw [hy]; exact hra) x hx)
    · exact Or.inr (TrivRT.cycle_induction Γ.rotation _ (· = Γ.edgeInv a) rfl
        (fun y hy => by rw [hy]; exact hrb) x hx)
  let p0 : {h : H // Γ.isOut h = true} := ⟨a, hout⟩
  have hda := dartsFrom_of_fixed Γ a hra
  have hdb := dartsFrom_of_fixed Γ _ hrb
  have hLX : legObj Γ c a = X := by
    have h := (signedColors_eq Γ c a).symm.trans eu
    rw [hda] at h
    exact (List.cons.inj h).1
  have hX : (c.color a).I = X.I :=
    (legObj_I Γ c a p0 (Or.inl rfl)).symm.trans (congrArg (fun Y : MV => Y.I) hLX)
  let G : (c.color p0.1).I → ℚ := fun x =>
    entry (φ a hu ≫ eqToHom (congrArg tensorList eu)) (cast hX x) *
      entry (φ _ hv ≫ eqToHom (congrArg tensorList ev)) (cast hX x)
  rw [stateSum_split Γ Γ' i a c c' φ φ' hR p0 (labSplit Γ Γ' i a c c' φ φ' hR hout) G, hN]
  · exact congrArg (· * stateSum Γ' c' φ') (Fintype.sum_equiv (Equiv.cast hX) _ _ fun x => rfl)
  · intro σ
    rw [finprod_factor_split hRest Γ Γ' i a c c' φ φ' hR σ {a, Γ.edgeInv a}
      (Set.insert_subset_iff.mpr ⟨Or.inl (Equiv.Perm.SameCycle.refl _ _),
        Set.singleton_subset_iff.mpr (Or.inr (Equiv.Perm.SameCycle.refl _ _))⟩),
      finprod_mem_pair hne]
    · refine congrArg (· * _) (congrArg₂ (· * ·) ?_ ?_)
      · unfold couponFactor
        rw [dif_pos hu, hC]
        refine Eq.trans ?_ (hE _ _ eu _ _).symm
        refine congrArg (entry (φ a hu)) (eq_of_heq ?_)
        refine (cast_heq _ _).trans (HEq.trans ?_ ((cast_heq _ _).trans (cast_heq _ _)).symm)
        exact (heq_apply (dartsIdx Γ c σ) hda).trans (legLab_heq Γ c σ a p0 (Or.inl rfl))
      · unfold couponFactor
        rw [dif_pos hv, hC]
        refine Eq.trans ?_ (hE _ _ ev _ _).symm
        refine congrArg (entry (φ _ hv)) (eq_of_heq ?_)
        refine (cast_heq _ _).trans (HEq.trans ?_ ((cast_heq _ _).trans (cast_heq _ _)).symm)
        exact (heq_apply (dartsIdx Γ c σ) hdb).trans
          (legLab_heq Γ c σ _ p0 (Or.inr (Γ.edgeInv_edgeInv a).symm))
    · intro x hx hxt
      exfalso
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxt
      rcases hcyc _ hx with h | h
      · exact hxt.1 h
      · exact hxt.2 h
    · intro x hx
      have hr := (TrivRT.mem_range_iff Γ i a hrange _).mp ⟨x, rfl⟩
      rcases hcyc _ hx with h | h
      · exact hr.1 h
      · exact hr.2 h

end MatVecM3a

section MatVecAssemble

open CategoryTheory MonoidalCategory SphericalGraph
open scoped Canon.Models.MatVec
open Canon.Models.MatVecStateSum

theorem comp_smul_id (f : 𝟙_ MV ⟶ 𝟙_ MV) (r : ℚ) :
    f ≫ (r • 𝟙 (𝟙_ MV)) = (scal f * r) • 𝟙 (𝟙_ MV) :=
  calc f ≫ (r • 𝟙 (𝟙_ MV)) = r • f := by rw [Linear.comp_smul, Category.comp_id]
    _ = r • (scal f • 𝟙 (𝟙_ MV)) := congrArg (r • ·) (eq_scal_smul_id f)
    _ = (scal f * r) • 𝟙 (𝟙_ MV) := by rw [smul_smul, mul_comm]

def matVecRTOf (h : M3Props) : RTEvaluation MV ℚ mvPivot where
  eval Γ c φ := stateSumHom Γ c φ
  eval_empty Γ c φ := by
    rw [stateSumHom, h.law_empty Γ c φ, one_smul]
  eval_rotate Γ c c' φ φ' s l B hs hs' e e' hcol hoff hrot :=
    congrArg (fun r : ℚ => r • 𝟙 (𝟙_ MV))
      (h.law_rotate Γ c c' φ φ' s l B hs hs' e e' hcol hoff hrot)
  eval_contract Γ Γ' i a c c' φ φ' s' V W X hu hv hs' eu ev e' hR hout hnc hi hφ :=
    congrArg (fun r : ℚ => r • 𝟙 (𝟙_ MV))
      (h.law_contract Γ Γ' i a c c' φ φ' s' V W X hu hv hs' eu ev e' hR hout hnc hi hφ)
  eval_loop Γ Γ' i a c c' φ φ' s' V hs hs' e e' hR hra hrb hi hφ :=
    congrArg (fun r : ℚ => r • 𝟙 (𝟙_ MV))
      (h.law_loop Γ Γ' i a c c' φ φ' s' V hs hs' e e' hR hra hrb hi hφ)
  eval_flower Γ Γ' i a c c' φ φ' hs e hR hra hrb := by
    rw [stateSumHom, stateSumHom, comp_smul_id, h.law_flower Γ Γ' i a c c' φ φ' hs e hR hra hrb]
  eval_segment Γ Γ' i a c c' φ φ' X hu hv eu ev hR hout hra hrb := by
    rw [stateSumHom, stateSumHom]
    exact (congrArg (fun r : ℚ => r • 𝟙 (𝟙_ MV))
      (h.law_segment Γ Γ' i a c c' φ φ' X hu hv eu ev hR hout hra hrb)).trans
      (comp_smul_id _ _).symm

theorem lawEmpty : LawEmpty := by
  intro H _ _ Γ c φ
  have : IsEmpty {h : H // Γ.isOut h = true} := ⟨fun h => isEmptyElim h.1⟩
  have : Unique (Lab Γ c) :=
    inferInstanceAs (Unique (∀ h : {h : H // Γ.isOut h = true}, (c.color h.1).I))
  rw [stateSum, finsum_unique, finprod_of_isEmpty]

structure M3PropsFive : Prop where
  law_rotate : LawRotate
  law_contract : LawContract
  law_loop : LawLoop
  law_flower : LawFlower
  law_segment : LawSegment

def matVecRTOf' (h : M3PropsFive) : RTEvaluation MV ℚ mvPivot :=
  matVecRTOf ⟨lawEmpty, h.law_rotate, h.law_contract, h.law_loop, h.law_flower, h.law_segment⟩

theorem matVecRTOf_eval (h : M3Props) {H : Type} [Finite H] (Γ : SphericalGraph H)
    (c : Γ.Coloring MV) (φ : Γ.Coupons c) :
    (matVecRTOf h).eval Γ c φ = stateSum Γ c φ • 𝟙 (𝟙_ MV) := rfl

end MatVecAssemble

section MatVecM3b

open CategoryTheory MonoidalCategory SphericalGraph
open scoped Canon.Models.MatVec
open Canon.Models.MatVecStateSum

theorem entry_heq {L L' : List MV} (hL : L = L') {φ : MultiplicitySpace L}
    {ψ : MultiplicitySpace L'} (hφ : HEq φ ψ) {i : Idx L} {j : Idx L'} (hi : HEq i j) :
    entry φ i = entry ψ j := by
  subst hL
  obtain rfl := eq_of_heq hφ
  obtain rfl := eq_of_heq hi
  rfl

theorem heq_comp_eqToHom {L L' : List MV} (e : L = L') (φ : MultiplicitySpace L) :
    HEq φ (φ ≫ eqToHom (congrArg tensorList e)) := by
  subst e
  rw [eqToHom_refl, Category.comp_id]

theorem idxAppend_heq {l₁ l₂ m₁ m₂ : List MV} (h₁ : l₁ = m₁) (h₂ : l₂ = m₂) {a : Idx l₁}
    {a' : Idx m₁} {b : Idx l₂} {b' : Idx m₂} (ha : HEq a a') (hb : HEq b b') :
    HEq (idxAppend l₁ l₂ a b) (idxAppend m₁ m₂ a' b') := by
  subst h₁ h₂
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  rfl

theorem dartsIdx_heq {H : Type} [Finite H] (Γ : SphericalGraph H) (c : Γ.Coloring MV)
    (σ : Lab Γ c) {ds es : List H} (h : ds = es) :
    HEq (dartsIdx Γ c σ ds) (dartsIdx Γ c σ es) := by
  subst h
  rfl

theorem mpr_heq' {α β : Type} (h : α = β) (b : β) : HEq (h.mpr b) b := by
  subst h
  rfl

theorem lab_heq {H : Type} [Finite H] {Γ : SphericalGraph H} {c : Γ.Coloring MV} (σ : Lab Γ c)
    {d d' : H} (h : d = d') (hd : Γ.isOut d = true) (hd' : Γ.isOut d' = true) :
    HEq (σ ⟨d, hd⟩) (σ ⟨d', hd'⟩) := by
  subst h
  rfl

theorem legLab_heq_out {H : Type} [Finite H] (Γ : SphericalGraph H) (c : Γ.Coloring MV)
    (σ : Lab Γ c) (d : H) (hd : Γ.isOut d = true) : HEq (legLab Γ c σ d) (σ ⟨d, hd⟩) := by
  unfold legLab
  split
  · next h => exact mpr_heq' (by unfold legObj edgeColor; rw [h]) _
  · next h => exact Bool.noConfusion (h.symm.trans hd)

theorem legLab_heq_in {H : Type} [Finite H] (Γ : SphericalGraph H) (c : Γ.Coloring MV)
    (σ : Lab Γ c) (d : H) (hd : Γ.isOut d = false) (hd' : Γ.isOut (Γ.edgeInv d) = true) :
    HEq (legLab Γ c σ d) (σ ⟨Γ.edgeInv d, hd'⟩) := by
  unfold legLab
  split
  · next h => exact Bool.noConfusion (h.symm.trans hd)
  · next h => exact mpr_heq' (by unfold legObj edgeColor; rw [h]) _

theorem couponEntry_eq_of_heq (h1 : M1Props) {H : Type} [Finite H] (Γ : SphericalGraph H)
    (c : Γ.Coloring MV) (σ : Lab Γ c) (s : H) (φ : MultiplicitySpace (Γ.signedColors c.color s))
    {L : List MV} (hL : Γ.signedColors c.color s = L) (ψ : MultiplicitySpace L) (hψ : HEq φ ψ)
    (j : Idx L) (hj : HEq (dartsIdx Γ c σ (dartsFrom Γ s)) j) :
    couponEntry Γ c σ s φ = entry ψ j := by
  rw [h1.couponEntry_eq]
  exact entry_heq hL hψ ((cast_heq _ _).trans hj)

theorem minimalPeriod_pos' {H : Type} [Finite H] (ρ : Equiv.Perm H) (x : H) :
    0 < Function.minimalPeriod ρ x := by
  refine Function.minimalPeriod_pos_of_mem_periodicPts ⟨orderOf ρ, orderOf_pos ρ, ?_⟩
  unfold Function.IsPeriodicPt Function.IsFixedPt
  rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
  rfl

theorem pow_minimalPeriod_apply {H : Type} (ρ : Equiv.Perm H) (x : H) :
    (ρ ^ Function.minimalPeriod ρ x) x = x := by
  rw [← Equiv.Perm.iterate_eq_pow]
  exact Function.iterate_minimalPeriod

theorem dartsFrom_eq_cons' {H : Type} [Finite H] (Γ : SphericalGraph H) (s : H) :
    dartsFrom Γ s = s :: (dartsFrom Γ s).tail := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos' Γ.rotation s).ne'
  unfold dartsFrom
  rw [hm, List.range_succ_eq_map, List.map_cons, List.tail_cons, pow_zero, Equiv.Perm.one_apply]

theorem dartsFrom_eq_concat' {H : Type} [Finite H] (Γ : SphericalGraph H) (s : H) :
    dartsFrom Γ s = (dartsFrom Γ s).dropLast ++ [Γ.rotation.symm s] := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos' Γ.rotation s).ne'
  have hp := pow_minimalPeriod_apply Γ.rotation s
  rw [hm, pow_succ', Equiv.Perm.mul_apply] at hp
  have e : (Γ.rotation ^ m) s = Γ.rotation.symm s := (Equiv.eq_symm_apply _).mpr hp
  unfold dartsFrom
  simp only [hm, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.dropLast_concat, e]

theorem dartsFrom_eq_concat₂ {H : Type} [Finite H] (Γ : SphericalGraph H) (s : H)
    (h2 : 2 ≤ Function.minimalPeriod Γ.rotation s) :
    dartsFrom Γ s = (dartsFrom Γ s).dropLast.dropLast ++
      [Γ.rotation.symm (Γ.rotation.symm s), Γ.rotation.symm s] := by
  obtain ⟨m, hm⟩ : ∃ m, Function.minimalPeriod Γ.rotation s = m + 2 :=
    ⟨_, (Nat.sub_add_cancel h2).symm⟩
  have hp := pow_minimalPeriod_apply Γ.rotation s
  rw [hm, pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hp
  have e1 : (Γ.rotation ^ (m + 1)) s = Γ.rotation.symm s := by
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (Equiv.eq_symm_apply _).mpr hp
  have e0 : (Γ.rotation ^ m) s = Γ.rotation.symm (Γ.rotation.symm s) :=
    (Equiv.eq_symm_apply _).mpr ((Equiv.eq_symm_apply _).mpr hp)
  have hdd : ∀ (A : List H) (x y : H), (A ++ [x, y]).dropLast.dropLast = A := fun A x y => by
    rw [show [x, y] = [x] ++ [y] from rfl, ← List.append_assoc, List.dropLast_concat,
      List.dropLast_concat]
  unfold dartsFrom
  simp only [hm, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.append_assoc, List.singleton_append, e0, e1]
  rw [hdd]

open scoped Classical in
def vtx {H : Type} [Finite H] (Γ : SphericalGraph H) (c : Γ.Coloring MV) (φ : Γ.Coupons c)
    (σ : Lab Γ c) (s : H) : ℚ :=
  if hs : c.isStart s = true then couponEntry Γ c σ s (φ s hs) else 1

theorem stateSum_eq_vtx {H : Type} [Finite H] (Γ : SphericalGraph H) (c : Γ.Coloring MV)
    (φ : Γ.Coupons c) : stateSum Γ c φ = ∑ᶠ σ, ∏ᶠ s, vtx Γ c φ σ s := rfl

theorem vtx_of_isStart {H : Type} [Finite H] {Γ : SphericalGraph H} {c : Γ.Coloring MV}
    (φ : Γ.Coupons c) (σ : Lab Γ c) {s : H} (hs : c.isStart s = true) :
    vtx Γ c φ σ s = couponEntry Γ c σ s (φ s hs) := dif_pos hs

theorem vtx_of_unique {H : Type} [Finite H] {Γ : SphericalGraph H} {c : Γ.Coloring MV}
    (φ : Γ.Coupons c) (σ : Lab Γ c) {s x : H} (hs : c.isStart s = true)
    (hx : Γ.rotation.SameCycle x s) (hne : x ≠ s) : vtx Γ c φ σ x = 1 :=
  dif_neg fun hx' => hne (c.start_unique x s hx' hs hx)

theorem finsum_split_equiv {A B Y : Type} [Finite A] [Fintype B] [Fintype Y] (f : A → B × Y)
    (hf : Function.Bijective f) (F : A → ℚ) :
    ∑ᶠ σ, F σ = ∑ τ, ∑ y, F ((Equiv.ofBijective f hf).symm (τ, y)) := by
  have := Fintype.ofFinite A
  rw [finsum_eq_sum_of_fintype, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.ofBijective f hf) _ _ fun σ =>
    congrArg F ((Equiv.ofBijective f hf).symm_apply_apply σ).symm

theorem rest_eq_mv (h1 : M1Props) (h2 : M2Props) {H H' : Type} [Finite H] [Finite H']
    (Γ : SphericalGraph H) (Γ' : SphericalGraph H') (i : H' → H) (a : H) {c : Γ.Coloring MV}
    {c' : Γ'.Coloring MV} (φ : Γ.Coupons c) (φ' : Γ'.Coupons c')
    (hR : Γ.IsEdgeRemoval Γ' i a φ φ') (σ : Lab Γ c) :
    ∏ᶠ h' ∈ (i ⁻¹' TrivRT.vertexPair Γ a)ᶜ,
        vtx Γ' c' φ' (labRestrict Γ c hR.2.2.1 (fun h => (hR.2.2.2 h).2.1) σ) h' =
      ∏ᶠ h ∈ (TrivRT.vertexPair Γ a)ᶜ, vtx Γ c φ σ h :=
  restEq_of entryEqToHom h1.couponEntry_eq h1.legObj_removal h1.dartsIdx_restrict
    h2.dartsFrom_removal Γ Γ' i a c c' φ φ' hR σ

open CategoryTheory MonoidalCategory SphericalGraph
open scoped Canon.Models.MatVec
open Canon.Models.MatVecStateSum

theorem dartsCov_mk {H : Type} [Finite H] (Γ : SphericalGraph H) (c : Γ.Coloring MV)
    (st : H → Bool) (ex : ∀ h : H, ∃ s : H, st s ∧ Γ.rotation.SameCycle h s)
    (un : ∀ s t : H, st s → st t → Γ.rotation.SameCycle s t → s = t) (σ : Lab Γ c) :
    ∀ ds : List H, dartsCov Γ ⟨c.color, st, ex, un⟩ σ ds = dartsCov Γ c σ ds
  | [] => rfl
  | [_] => rfl
  | d :: e :: ds =>
      congrArg (fun f => (legCov Γ c σ d ⊗ₘ f) ≫ (λ_ (𝟙_ MV)).hom)
        (dartsCov_mk Γ c st ex un σ (e :: ds))

theorem couponEntry_mk {H : Type} [Finite H] (Γ : SphericalGraph H) (c : Γ.Coloring MV)
    (st : H → Bool) (ex : ∀ h : H, ∃ s : H, st s ∧ Γ.rotation.SameCycle h s)
    (un : ∀ s t : H, st s → st t → Γ.rotation.SameCycle s t → s = t) (σ : Lab Γ c) (s : H)
    (φ : MultiplicitySpace (Γ.signedColors c.color s)) :
    couponEntry Γ ⟨c.color, st, ex, un⟩ σ s φ = couponEntry Γ c σ s φ := by
  unfold couponEntry
  rw [dartsCov_mk]

theorem couponEntry_rotate (h0 : M0Props) (h1 : M1Props) (h2 : M2Props) {H : Type} [Finite H]
    (Γ : SphericalGraph H) (c : Γ.Coloring MV) (σ : Lab Γ c) (s : H) (l : List MV) (B : MV)
    (φ : MultiplicitySpace (Γ.signedColors c.color s))
    (φ' : MultiplicitySpace (Γ.signedColors c.color (Γ.rotation.symm s)))
    (e : Γ.signedColors c.color s = l ++ [B])
    (e' : Γ.signedColors c.color (Γ.rotation.symm s) = B :: l)
    (hrot : φ' ≫ eqToHom (congrArg tensorList e') =
      rotateMultiplicity ℚ l B (mvPivot B) (φ ≫ eqToHom (congrArg tensorList e))) :
    couponEntry Γ c σ (Γ.rotation.symm s) φ' = couponEntry Γ c σ s φ := by
  have hDs := dartsFrom_eq_concat' Γ s
  have hDt := h2.dartsFrom_rotation_symm Γ s
  have hE : (dartsFrom Γ s).dropLast.map (legObj Γ c) ++ [legObj Γ c (Γ.rotation.symm s)] =
      l ++ [B] := by
    rw [← List.map_singleton (f := legObj Γ c) (a := Γ.rotation.symm s), ← List.map_append,
      ← hDs, ← signedColors_eq, e]
  obtain ⟨hl, hB⟩ := List.append_inj' hE rfl
  have hB' : legObj Γ c (Γ.rotation.symm s) = B := (List.cons.inj hB).1
  have hu : HEq (dartsIdx Γ c σ (dartsFrom Γ s).dropLast)
      (cast (congrArg Idx hl) (dartsIdx Γ c σ (dartsFrom Γ s).dropLast)) := (cast_heq _ _).symm
  have hb : HEq (legLab Γ c σ (Γ.rotation.symm s))
      (cast (congrArg (fun X : MV => X.I) hB') (legLab Γ c σ (Γ.rotation.symm s))) :=
    (cast_heq _ _).symm
  rw [couponEntry_eq_of_heq h1 Γ c σ _ φ' e' _ ((heq_comp_eqToHom e' φ').trans (heq_of_eq hrot))
      (idxAppend [B] l _ _)
      ((dartsIdx_heq Γ c σ hDt).trans ((h1.dartsIdx_append Γ c σ [Γ.rotation.symm s] _).trans
        (idxAppend_heq hB hl hb hu))),
    couponEntry_eq_of_heq h1 Γ c σ s φ e _ (heq_comp_eqToHom e φ) (idxAppend l [B] _ _)
      ((dartsIdx_heq Γ c σ hDs).trans ((h1.dartsIdx_append Γ c σ _ [Γ.rotation.symm s]).trans
        (idxAppend_heq hl hB hu hb)))]
  exact h0.entry_multiplicityRotation l B _ _ _

theorem lawRotate_of (h0 : M0Props) (h1 : M1Props) (h2 : M2Props) : LawRotate := by
  intro H _ Γ c c' φ φ' s l B hs hs' e e' hcol hoff hrot
  obtain ⟨col', st', ex', un'⟩ := c'
  obtain rfl : col' = c.color := hcol
  rw [stateSum_eq_vtx, stateSum_eq_vtx]
  refine finsum_congr fun σ => ?_
  let S : Set H := {h | Γ.rotation.SameCycle h s}
  have hsS : Γ.rotation.SameCycle (Γ.rotation.symm s) s :=
    Equiv.Perm.sameCycle_symm_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
  rw [TrivRT.finprod_split _ S, TrivRT.finprod_split (vtx Γ c φ σ) S]
  congr 1
  · rw [TrivRT.finprod_mem_of_support _ S {Γ.rotation.symm s} (Set.singleton_subset_iff.mpr hsS)
        (fun x hx hxt => vtx_of_unique φ' σ hs' (Equiv.Perm.SameCycle.trans hx hsS.symm) hxt),
      TrivRT.finprod_mem_of_support _ S {s}
        (Set.singleton_subset_iff.mpr (Equiv.Perm.SameCycle.refl _ _))
        (fun x hx hxt => vtx_of_unique φ σ hs hx hxt),
      finprod_mem_singleton, finprod_mem_singleton, vtx_of_isStart φ' σ hs',
      vtx_of_isStart φ σ hs]
    exact (couponEntry_mk Γ c st' ex' un' σ _ _).trans
      (couponEntry_rotate h0 h1 h2 Γ c σ s l B (φ s hs) (φ' _ hs') e e' hrot)
  · refine finprod_mem_congr rfl fun x hx => ?_
    obtain ⟨hst, hφ⟩ := hoff x hx
    by_cases hsx : c.isStart x = true
    · have h' := hφ (hst.trans hsx) hsx rfl
      rw [eqToHom_refl, Category.comp_id] at h'
      rw [vtx_of_isStart φ' σ (hst.trans hsx), vtx_of_isStart φ σ hsx, h']
      exact couponEntry_mk Γ c st' ex' un' σ x _
    · unfold vtx
      rw [dif_neg hsx, dif_neg (hst ▸ hsx)]

open CategoryTheory MonoidalCategory SphericalGraph
open scoped Canon.Models.MatVec
open Canon.Models.MatVecStateSum

theorem prod_heq {A A' B B' : Type} (hA : A = A') (hB : B = B') {x : A} {x' : A'} {y : B}
    {y' : B'} (hx : HEq x x') (hy : HEq y y') : HEq (x, y) (x', y') := by
  subst hA hB
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hy
  rfl

def toSigned (X : MV) : (b : Bool) → X.I → (signedObj X b).I
  | true, x => x
  | false, x => x

theorem toSigned_heq (X : MV) (b : Bool) (x : X.I) : HEq (toSigned X b x) x := by
  cases b <;> rfl

theorem sum_legCap_of (h1 : M1Props) (X : MV) (b : Bool)
    (F : (signedObj X b).I → (signedObj X (!b)).I → ℚ) :
    ∑ y, ∑ z, F y z * Canon.Models.MatVec.mat (legCap mvPivot X b) (y, z) PUnit.unit =
      ∑ x : X.I, F (toSigned X b x) (toSigned X (!b) x) := by
  cases b
  · refine Finset.sum_congr rfl fun y _ => ?_
    refine (Finset.sum_congr rfl fun z _ => congrArg (F y z * ·) (h1.legCap_false X y z)).trans ?_
    simp only [mul_ite, mul_one, mul_zero]
    exact (Finset.sum_ite_eq Finset.univ y (F y)).trans (if_pos (Finset.mem_univ _))
  · refine Finset.sum_congr rfl fun y _ => ?_
    refine (Finset.sum_congr rfl fun z _ => congrArg (F y z * ·) (h1.legCap_true X y z)).trans ?_
    simp only [mul_ite, mul_one, mul_zero]
    exact (Finset.sum_ite_eq Finset.univ y (F y)).trans (if_pos (Finset.mem_univ _))

theorem lab_split_exists (h1 : M1Props) {H H' : Type} [Finite H] [Finite H']
    (Γ : SphericalGraph H) (Γ' : SphericalGraph H') (i : H' → H) (a : H) (c : Γ.Coloring MV)
    (c' : Γ'.Coloring MV) (φ : Γ.Coupons c) (φ' : Γ'.Coupons c')
    (hR : Γ.IsEdgeRemoval Γ' i a φ φ') :
    ∃ (Q : Type) (_ : Fintype Q) (f : Lab Γ c → Lab Γ' c' × Q), Function.Bijective f ∧
      (∀ σ, (f σ).1 = labRestrict Γ c hR.2.2.1 (fun h => (hR.2.2.2 h).2.1) σ) ∧
      Q = (Γ.edgeColor c.color a).I ∧
      ∀ σ, HEq (legLab Γ c σ a) (f σ).2 ∧ HEq (legLab Γ c σ (Γ.edgeInv a)) (f σ).2 := by
  cases hb : Γ.isOut a
  · have hα : Γ.isOut (Γ.edgeInv a) = true := by rw [Γ.isOut_edgeInv, hb]; rfl
    refine ⟨_, inferInstance, fun σ => (labRestrict Γ c hR.2.2.1 (fun h => (hR.2.2.2 h).2.1) σ,
      σ ⟨Γ.edgeInv a, hα⟩), h1.lab_split_inv Γ Γ' i a c c' φ φ' hR hα, fun _ => rfl, ?_,
      fun σ => ⟨legLab_heq_in Γ c σ a hb hα, legLab_heq_out Γ c σ _ hα⟩⟩
    unfold edgeColor
    rw [hb]
    rfl
  · have hα : Γ.isOut (Γ.edgeInv a) = false := by rw [Γ.isOut_edgeInv, hb]; rfl
    have hαα : Γ.isOut (Γ.edgeInv (Γ.edgeInv a)) = true := by rw [Γ.edgeInv_edgeInv]; exact hb
    refine ⟨_, inferInstance, fun σ => (labRestrict Γ c hR.2.2.1 (fun h => (hR.2.2.2 h).2.1) σ,
      σ ⟨a, hb⟩), h1.lab_split Γ Γ' i a c c' φ φ' hR hb, fun _ => rfl, ?_,
      fun σ => ⟨legLab_heq_out Γ c σ a hb, (legLab_heq_in Γ c σ _ hα hαα).trans
        (lab_heq σ (Γ.edgeInv_edgeInv a) hαα hb)⟩⟩
    unfold edgeColor
    rw [hb]
    rfl

theorem lawLoop_of (h0 : M0Props) (h1 : M1Props) (h2 : M2Props) : LawLoop := by
  intro H H' _ _ Γ Γ' i a c c' φ φ' s' V hs hs' e e' hR hra hrb hi hφ
  obtain ⟨hinj, hrange, -, hR2⟩ := id hR
  obtain ⟨Q, _, f, hf, hf1, hQ, hf2⟩ := lab_split_exists h1 Γ Γ' i a c c' φ φ' hR
  have := Fintype.ofFinite (Lab Γ' c')
  have hne : Γ.edgeInv a ≠ a := Γ.edgeInv_ne a
  have hab : Γ.rotation.SameCycle (Γ.edgeInv a) a := by
    rw [← hra]
    exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
  have htb : Γ.rotation.SameCycle (Γ.rotation (Γ.edgeInv a)) (Γ.edgeInv a) :=
    Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
  have ht : Γ.rotation (Γ.edgeInv a) ∈ TrivRT.vertexPair Γ a := Or.inr htb
  have hs'S : s' ∈ i ⁻¹' TrivRT.vertexPair Γ a := by
    show i s' ∈ TrivRT.vertexPair Γ a
    rw [hi]
    exact ht
  have hΓ : ∀ σ, ∏ᶠ h, vtx Γ c φ σ h = vtx Γ c φ σ (Γ.rotation (Γ.edgeInv a)) *
      ∏ᶠ h' ∈ (i ⁻¹' TrivRT.vertexPair Γ a)ᶜ,
        vtx Γ' c' φ' (labRestrict Γ c hR.2.2.1 (fun h => (hR.2.2.2 h).2.1) σ) h' := by
    intro σ
    rw [TrivRT.finprod_split (vtx Γ c φ σ) (TrivRT.vertexPair Γ a),
      rest_eq_mv h1 h2 Γ Γ' i a φ φ' hR σ,
      TrivRT.finprod_mem_of_support _ _ {Γ.rotation (Γ.edgeInv a)}
        (Set.singleton_subset_iff.mpr ht) (fun x hx hxt => vtx_of_unique φ σ hs
          ((hx.elim id fun h => h.trans hab).trans (htb.trans hab).symm) hxt),
      finprod_mem_singleton]
  have hΓ' : ∀ τ, ∏ᶠ h', vtx Γ' c' φ' τ h' = vtx Γ' c' φ' τ s' *
      ∏ᶠ h' ∈ (i ⁻¹' TrivRT.vertexPair Γ a)ᶜ, vtx Γ' c' φ' τ h' := by
    intro τ
    rw [TrivRT.finprod_split (vtx Γ' c' φ' τ) (i ⁻¹' TrivRT.vertexPair Γ a),
      TrivRT.finprod_mem_of_support _ _ {s'} (Set.singleton_subset_iff.mpr hs'S)
        (fun x hx hxt => vtx_of_unique φ' τ hs' (TrivRT.merge_loop Γ Γ' i a hinj hrange
          (fun h => (hR2 h).2.2.1) s' hra hi x hx) hxt),
      finprod_mem_singleton]
  have hper : 2 ≤ Function.minimalPeriod Γ.rotation (Γ.rotation (Γ.edgeInv a)) := by
    by_contra hlt
    have hp1 : Function.minimalPeriod Γ.rotation (Γ.rotation (Γ.edgeInv a)) = 1 := by
      have := minimalPeriod_pos' Γ.rotation (Γ.rotation (Γ.edgeInv a))
      omega
    have hfix := Function.minimalPeriod_eq_one_iff_isFixedPt.mp hp1
    exact hne (Γ.rotation.injective ((Γ.rotation.injective hfix).trans hra.symm))
  have hDt : dartsFrom Γ (Γ.rotation (Γ.edgeInv a)) =
      (dartsFrom Γ (Γ.rotation (Γ.edgeInv a))).dropLast.dropLast ++ [a, Γ.edgeInv a] := by
    have h := dartsFrom_eq_concat₂ Γ _ hper
    rwa [Equiv.symm_apply_apply, (Equiv.symm_apply_eq _).mpr hra.symm] at h
  have hE := (signedColors_eq Γ c (Γ.rotation (Γ.edgeInv a))).symm.trans e
  rw [hDt, List.map_append] at hE
  obtain ⟨hdd, h2l⟩ := List.append_inj' hE rfl
  have hY := (List.cons.inj h2l).1
  have hZ := (List.cons.inj (List.cons.inj h2l).2).1
  have hD' := h2.dartsFrom_loop Γ Γ' i a φ φ' s' hR hra hrb hi
  have hv : (dartsFrom Γ' s').map (legObj Γ' c') = V := (signedColors_eq Γ' c' s').symm.trans e'
  rw [stateSum_eq_vtx, stateSum_eq_vtx, finsum_split_equiv f hf, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hτ : ∀ q, labRestrict Γ c hR.2.2.1 (fun h => (hR.2.2.2 h).2.1)
      ((Equiv.ofBijective f hf).symm (τ, q)) = τ := fun q => by
    rw [← hf1]
    exact congrArg Prod.fst ((Equiv.ofBijective f hf).apply_symm_apply (τ, q))
  have hq : ∀ q, (f ((Equiv.ofBijective f hf).symm (τ, q))).2 = q := fun q =>
    congrArg Prod.snd ((Equiv.ofBijective f hf).apply_symm_apply (τ, q))
  have hsum : ∑ q, ∏ᶠ h, vtx Γ c φ ((Equiv.ofBijective f hf).symm (τ, q)) h =
      ∑ q, vtx Γ c φ ((Equiv.ofBijective f hf).symm (τ, q)) (Γ.rotation (Γ.edgeInv a)) *
        ∏ᶠ h' ∈ (i ⁻¹' TrivRT.vertexPair Γ a)ᶜ, vtx Γ' c' φ' τ h' :=
    Finset.sum_congr rfl fun q _ => by rw [hΓ, hτ q]
  rw [hΓ' τ, hsum, ← Finset.sum_mul]
  congr 1
  rw [vtx_of_isStart φ' τ hs',
    couponEntry_eq_of_heq h1 Γ' c' τ s' _ e' _
      ((heq_comp_eqToHom e' _).trans (heq_of_eq (hφ.trans (Category.assoc _ _ _).symm)))
      (cast (congrArg Idx hv) (dartsIdx Γ' c' τ (dartsFrom Γ' s'))) (cast_heq _ _).symm,
    h0.entry_partialCap, sum_legCap_of h1]
  symm
  refine Fintype.sum_equiv (Equiv.cast hQ) _ _ fun q => ?_
  rw [vtx_of_isStart φ _ hs]
  refine couponEntry_eq_of_heq h1 Γ c _ _ (φ _ hs) e _ (heq_comp_eqToHom e _) _
    ((dartsIdx_heq Γ c _ hDt).trans ((h1.dartsIdx_append Γ c _ _ [a, Γ.edgeInv a]).trans
      (idxAppend_heq hdd h2l ?_ ?_)))
  · have hr := h1.dartsIdx_restrict Γ Γ' i a c c' φ φ' hR
      ((Equiv.ofBijective f hf).symm (τ, q)) (dartsFrom Γ' s')
    rw [hτ q] at hr
    exact (dartsIdx_heq Γ c _ hD'.symm).trans (hr.symm.trans (cast_heq _ _).symm)
  · have hq' := hq q
    exact prod_heq (congrArg (fun X : MV => X.I) hY) (congrArg (fun X : MV => X.I) hZ)
      ((hf2 _).1.trans ((heq_of_eq hq').trans ((cast_heq _ _).symm.trans
        (toSigned_heq _ _ _).symm)))
      ((hf2 _).2.trans ((heq_of_eq hq').trans ((cast_heq _ _).symm.trans
        (toSigned_heq _ _ _).symm)))

open CategoryTheory MonoidalCategory SphericalGraph
open scoped Canon.Models.MatVec
open Canon.Models.MatVecStateSum

theorem lawContract_of (h0 : M0Props) (h1 : M1Props) (h2 : M2Props) : LawContract := by
  intro H H' _ _ Γ Γ' i a c c' φ φ' s' V W X hu hv hs' eu ev e' hR hout hnc hs'eq hφ
  obtain ⟨hinj, hrange, -, hR2⟩ := id hR
  obtain ⟨Q, _, f, hf, hf1, hQ, hf2⟩ := lab_split_exists h1 Γ Γ' i a c c' φ φ' hR
  have := Fintype.ofFinite (Lab Γ' c')
  have hra : Γ.rotation.SameCycle (Γ.rotation a) a :=
    Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
  have hmem : Γ.rotation a ∈ TrivRT.vertexPair Γ a := Or.inl hra
  have hbm : Γ.edgeInv a ∈ TrivRT.vertexPair Γ a := Or.inr (Equiv.Perm.SameCycle.refl _ _)
  have hdist : Γ.rotation a ≠ Γ.edgeInv a := fun e => hnc (e ▸ hra).symm
  have hs'S : s' ∈ i ⁻¹' TrivRT.vertexPair Γ a := by
    show i s' ∈ TrivRT.vertexPair Γ a
    rw [hs'eq]
    split_ifs
    · exact Or.inr (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))
    · exact hmem
  have hΓ : ∀ σ, ∏ᶠ h, vtx Γ c φ σ h =
      (vtx Γ c φ σ (Γ.rotation a) * vtx Γ c φ σ (Γ.edgeInv a)) *
      ∏ᶠ h' ∈ (i ⁻¹' TrivRT.vertexPair Γ a)ᶜ,
        vtx Γ' c' φ' (labRestrict Γ c hR.2.2.1 (fun h => (hR.2.2.2 h).2.1) σ) h' := by
    intro σ
    rw [TrivRT.finprod_split (vtx Γ c φ σ) (TrivRT.vertexPair Γ a),
      rest_eq_mv h1 h2 Γ Γ' i a φ φ' hR σ,
      TrivRT.finprod_mem_of_support (vtx Γ c φ σ) _ {Γ.rotation a, Γ.edgeInv a}
        (Set.insert_subset_iff.mpr ⟨hmem, Set.singleton_subset_iff.mpr hbm⟩)
        (fun x hx hxt => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxt
          rcases hx with hx | hx
          · exact vtx_of_unique φ σ hu (hx.trans hra.symm) hxt.1
          · exact vtx_of_unique φ σ hv hx hxt.2),
      finprod_mem_pair hdist]
  have hΓ' : ∀ τ, ∏ᶠ h', vtx Γ' c' φ' τ h' = vtx Γ' c' φ' τ s' *
      ∏ᶠ h' ∈ (i ⁻¹' TrivRT.vertexPair Γ a)ᶜ, vtx Γ' c' φ' τ h' := by
    intro τ
    rw [TrivRT.finprod_split (vtx Γ' c' φ' τ) (i ⁻¹' TrivRT.vertexPair Γ a),
      TrivRT.finprod_mem_of_support (vtx Γ' c' φ' τ) _ {s'} (Set.singleton_subset_iff.mpr hs'S)
        (fun x hx hxt => vtx_of_unique φ' τ hs' (TrivRT.merge_contract Γ Γ' i a hinj hrange
          (fun h => (hR2 h).2.2.1) s' hnc hs'eq x hx) hxt),
      finprod_mem_singleton]
  have hDu : dartsFrom Γ (Γ.rotation a) = (dartsFrom Γ (Γ.rotation a)).dropLast ++ [a] := by
    have h := dartsFrom_eq_concat' Γ (Γ.rotation a)
    rwa [Equiv.symm_apply_apply] at h
  have hDv := dartsFrom_eq_cons' Γ (Γ.edgeInv a)
  have hD' := h2.dartsFrom_merge Γ Γ' i a φ φ' s' hR hnc hs'eq
  generalize (dartsFrom Γ (Γ.rotation a)).dropLast = dl at hDu hD'
  generalize (dartsFrom Γ (Γ.edgeInv a)).tail = tl at hDv hD'
  have hEu := (signedColors_eq Γ c (Γ.rotation a)).symm.trans eu
  rw [hDu, List.map_append] at hEu
  obtain ⟨hV, hX1⟩ := List.append_inj' hEu rfl
  have hEv := (signedColors_eq Γ c (Γ.edgeInv a)).symm.trans ev
  rw [hDv, List.map_cons] at hEv
  obtain ⟨hXd, hW⟩ := List.cons.inj hEv
  have hX : legObj Γ c a = X := (List.cons.inj hX1).1
  have hEX : Γ.edgeColor c.color a = X := by
    rw [← hX]
    show _ = signedObj _ (Γ.isOut a)
    rw [hout]
    rfl
  have hQX : Q = X.I := hQ.trans (congrArg (fun Y : MV => Y.I) hEX)
  have hLO : ∀ l : List H', l.map (legObj Γ' c') = (l.map i).map (legObj Γ c) := fun l => by
    rw [List.map_map]
    exact List.map_congr_left fun h _ => h1.legObj_removal Γ Γ' i a c c' φ φ' hR h
  have hds1 : ((dartsFrom Γ' s').take dl.length).map i = dl := by
    rw [List.map_take, hD', List.take_left]
  have hds2 : ((dartsFrom Γ' s').drop dl.length).map i = tl := by
    rw [List.map_drop, hD', List.drop_left]
  have hv1 : ((dartsFrom Γ' s').take dl.length).map (legObj Γ' c') = V := by
    rw [hLO, hds1, hV]
  have hw1 : ((dartsFrom Γ' s').drop dl.length).map (legObj Γ' c') = W := by
    rw [hLO, hds2, hW]
  rw [stateSum_eq_vtx, stateSum_eq_vtx, finsum_split_equiv f hf, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hτ : ∀ q, labRestrict Γ c hR.2.2.1 (fun h => (hR.2.2.2 h).2.1)
      ((Equiv.ofBijective f hf).symm (τ, q)) = τ := fun q => by
    rw [← hf1]
    exact congrArg Prod.fst ((Equiv.ofBijective f hf).apply_symm_apply (τ, q))
  have hq : ∀ q, (f ((Equiv.ofBijective f hf).symm (τ, q))).2 = q := fun q =>
    congrArg Prod.snd ((Equiv.ofBijective f hf).apply_symm_apply (τ, q))
  have hsum : ∑ q, ∏ᶠ h, vtx Γ c φ ((Equiv.ofBijective f hf).symm (τ, q)) h =
      ∑ q, (vtx Γ c φ ((Equiv.ofBijective f hf).symm (τ, q)) (Γ.rotation a) *
        vtx Γ c φ ((Equiv.ofBijective f hf).symm (τ, q)) (Γ.edgeInv a)) *
        ∏ᶠ h' ∈ (i ⁻¹' TrivRT.vertexPair Γ a)ᶜ, vtx Γ' c' φ' τ h' :=
    Finset.sum_congr rfl fun q _ => by rw [hΓ, hτ q]
  rw [hΓ' τ, hsum, ← Finset.sum_mul]
  congr 1
  rw [vtx_of_isStart φ' τ hs',
    couponEntry_eq_of_heq h1 Γ' c' τ s' _ e' _ ((heq_comp_eqToHom e' _).trans (heq_of_eq hφ))
      (idxAppend V W (cast (congrArg Idx hv1) (dartsIdx Γ' c' τ _))
        (cast (congrArg Idx hw1) (dartsIdx Γ' c' τ _)))
      ((dartsIdx_heq Γ' c' τ (List.take_append_drop dl.length _).symm).trans
        ((h1.dartsIdx_append Γ' c' τ _ _).trans
          (idxAppend_heq hv1 hw1 (cast_heq _ _).symm (cast_heq _ _).symm))),
    h0.entry_compositionMap]
  symm
  refine Fintype.sum_equiv (Equiv.cast hQX) _ _ fun q => ?_
  have hr1 := h1.dartsIdx_restrict Γ Γ' i a c c' φ φ' hR
    ((Equiv.ofBijective f hf).symm (τ, q)) ((dartsFrom Γ' s').take dl.length)
  have hr2 := h1.dartsIdx_restrict Γ Γ' i a c c' φ φ' hR
    ((Equiv.ofBijective f hf).symm (τ, q)) ((dartsFrom Γ' s').drop dl.length)
  rw [hτ q] at hr1 hr2
  have hx : ∀ {Z : Type} (z : Z), HEq z (f ((Equiv.ofBijective f hf).symm (τ, q))).2 →
      HEq z (Equiv.cast hQX q) := fun z hz =>
    hz.trans ((heq_of_eq (hq q)).trans (cast_heq _ _).symm)
  rw [vtx_of_isStart φ _ hu, vtx_of_isStart φ _ hv]
  congr 1
  · refine couponEntry_eq_of_heq h1 Γ c _ _ (φ _ hu) eu _ (heq_comp_eqToHom eu _) _
      ((dartsIdx_heq Γ c _ hDu).trans ((h1.dartsIdx_append Γ c _ dl [a]).trans
        (idxAppend_heq hV hX1 ?_ (hx _ (hf2 _).1))))
    exact (dartsIdx_heq Γ c _ hds1.symm).trans (hr1.symm.trans (cast_heq _ _).symm)
  · refine couponEntry_eq_of_heq h1 Γ c _ _ (φ _ hv) ev _ (heq_comp_eqToHom ev _) _
      ((dartsIdx_heq Γ c _ hDv).trans ((h1.dartsIdx_append Γ c _ [Γ.edgeInv a] tl).trans
        (idxAppend_heq (congrArg (· :: []) hXd) hW (hx _ (hf2 _).2) ?_)))
    exact (dartsIdx_heq Γ c _ hds2.symm).trans (hr2.symm.trans (cast_heq _ _).symm)

end MatVecM3b

section MatVecM4

open CategoryTheory MonoidalCategory SphericalGraph
open scoped Canon.Models.MatVec
open Canon.Models.MatVecStateSum Canon.Models.MatVec

theorem matVecRTOf_flower_plane (h : M3Props)
    (φ : flowerGraph.Coupons (flowerColoring Canon.Models.MatVec.plane))
    (hφ : φ true rfl ≫ eqToHom (congrArg tensorList (flower_signedColors plane)) =
      legCup mvPivot plane true) :
    (matVecRTOf h).eval flowerGraph (flowerColoring plane) φ = (2 : ℚ) • 𝟙 (𝟙_ MV) := by
  rw [eval_flowerGraph ℚ mvPivot (matVecRTOf h) plane φ]
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ legCap mvPivot plane true) hφ).trans (hom_ext fun u v => ?_))
  show mat (X := 𝟙_ MV) (Y := 𝟙_ MV) ((η_ (ᘁ(ᘁplane : MV) : MV) (ᘁplane : MV) ≫
      (PivotalCategory.pivot plane).inv ▷ (ᘁplane : MV)) ≫ ε_ (ᘁplane : MV) plane) u v =
    mat ((2 : ℚ) • 𝟙 (𝟙_ MV)) u v
  rw [mat_comp, sum_tensor, mat_smul, mat_id]
  simp only [mat_comp, mat_whiskerRight, mat_coevaluation, mat_pivot_inv, mat_evaluation,
    sum_tensor, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, unit_eq_iff, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rfl

theorem scal_smul_id (r : ℚ) : scal (r • 𝟙 (𝟙_ MV)) = r := by
  rw [scal, mat_smul, mat_id, if_pos rfl, mul_one]

theorem flowerTwo_of (h : M3Props) : FlowerTwo := fun φ hφ =>
  (scal_smul_id _).symm.trans ((congrArg scal ((matVecRTOf_eval h _ _ φ).symm.trans
    (matVecRTOf_flower_plane h φ hφ))).trans (scal_smul_id 2))

theorem matVecRTOf_segment (h : M3Props) (h0 : M0Props) (X : MV)
    (φ : segmentGraph.Coupons (segmentColoring X)) :
    (matVecRTOf h).eval segmentGraph (segmentColoring X) φ =
      (∑ x : X.I,
        entry (φ true rfl ≫ eqToHom (congrArg tensorList (segment_signedColors_true X))) x *
        entry (φ false rfl ≫ eqToHom (congrArg tensorList (segment_signedColors_false X))) x) •
        𝟙 (𝟙_ MV) := by
  rw [eval_segmentGraph ℚ mvPivot (matVecRTOf h) X φ]
  exact (eq_scal_smul_id _).trans (congrArg (· • 𝟙 (𝟙_ MV)) (h0.scal_compositionMap_nil X _ _))

def thetaColoringMV : thetaGraph.Coloring MV :=
  Coloring.ofLabel thetaGraph thetaVertex 6 (by decide) (by decide)
    (fun _ => Canon.Models.MatVec.plane) (fun h => decide (h = 0 ∨ h = 3)) (by decide)
    (by decide)

theorem theta_minimalPeriod (h : Fin 6) : Function.minimalPeriod thetaGraph.rotation h = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  fin_cases h <;>
  exact Function.minimalPeriod_eq_prime (by unfold Function.IsPeriodicPt Function.IsFixedPt; decide)
    (by unfold Function.IsFixedPt; decide)

theorem theta_dartsFrom_zero : dartsFrom thetaGraph 0 = [0, 1, 2] := by
  unfold dartsFrom
  rw [theta_minimalPeriod]
  decide

theorem theta_dartsFrom_three : dartsFrom thetaGraph 3 = [3, 4, 5] := by
  unfold dartsFrom
  rw [theta_minimalPeriod]
  decide

theorem theta_signedColors_zero :
    thetaGraph.signedColors thetaColoringMV.color 0 = [plane, plane, plane] := by
  rw [signedColors_eq, theta_dartsFrom_zero]
  rfl

theorem theta_signedColors_three : thetaGraph.signedColors thetaColoringMV.color 3 =
    [(ᘁplane : MV), (ᘁplane : MV), (ᘁplane : MV)] := by
  rw [signedColors_eq, theta_dartsFrom_three]
  rfl

theorem stateSum_theta (h1 : M1Props) (φ : thetaGraph.Coupons thetaColoringMV) :
    stateSum thetaGraph thetaColoringMV φ = ∑ᶠ σ : Lab thetaGraph thetaColoringMV,
      entry (φ 0 rfl ≫ eqToHom (congrArg tensorList theta_signedColors_zero))
          ((σ ⟨0, rfl⟩, σ ⟨1, rfl⟩, σ ⟨2, rfl⟩) : Fin 2 × Fin 2 × Fin 2) *
        entry (φ 3 rfl ≫ eqToHom (congrArg tensorList theta_signedColors_three))
          ((σ ⟨0, rfl⟩, σ ⟨2, rfl⟩, σ ⟨1, rfl⟩) : Fin 2 × Fin 2 × Fin 2) := by
  rw [stateSum_eq_vtx]
  refine finsum_congr fun σ => ?_
  rw [finprod_eq_prod_of_fintype, Fin.prod_univ_six]
  have h1' : vtx thetaGraph thetaColoringMV φ σ 1 = 1 := dif_neg (by decide)
  have h2' : vtx thetaGraph thetaColoringMV φ σ 2 = 1 := dif_neg (by decide)
  have h4' : vtx thetaGraph thetaColoringMV φ σ 4 = 1 := dif_neg (by decide)
  have h5' : vtx thetaGraph thetaColoringMV φ σ 5 = 1 := dif_neg (by decide)
  have hA := couponEntry_eq_of_heq h1 thetaGraph thetaColoringMV σ 0 (φ 0 rfl)
    theta_signedColors_zero _ (heq_comp_eqToHom theta_signedColors_zero (φ 0 rfl))
    ((σ ⟨0, rfl⟩, σ ⟨1, rfl⟩, σ ⟨2, rfl⟩) : Fin 2 × Fin 2 × Fin 2)
    ((dartsIdx_heq _ _ σ theta_dartsFrom_zero).trans
      (prod_heq rfl rfl (legLab_heq_out _ _ σ 0 rfl)
        (prod_heq rfl rfl (legLab_heq_out _ _ σ 1 rfl) (legLab_heq_out _ _ σ 2 rfl))))
  have hB := couponEntry_eq_of_heq h1 thetaGraph thetaColoringMV σ 3 (φ 3 rfl)
    theta_signedColors_three _ (heq_comp_eqToHom theta_signedColors_three (φ 3 rfl))
    ((σ ⟨0, rfl⟩, σ ⟨2, rfl⟩, σ ⟨1, rfl⟩) : Fin 2 × Fin 2 × Fin 2)
    ((dartsIdx_heq _ _ σ theta_dartsFrom_three).trans
      (prod_heq rfl rfl
        ((legLab_heq_in _ _ σ 3 rfl (by decide)).trans (lab_heq σ (by decide) _ rfl))
        (prod_heq rfl rfl
          ((legLab_heq_in _ _ σ 4 rfl (by decide)).trans (lab_heq σ (by decide) _ rfl))
          ((legLab_heq_in _ _ σ 5 rfl (by decide)).trans (lab_heq σ (by decide) _ rfl)))))
  rw [h1', h2', h4', h5', vtx_of_isStart φ σ rfl, vtx_of_isStart φ σ rfl, hA, hB, mul_one,
    mul_one, mul_one, mul_one]

theorem matVecRTOf_theta (h : M3Props) (h1 : M1Props) (φ : thetaGraph.Coupons thetaColoringMV) :
    (matVecRTOf h).eval thetaGraph thetaColoringMV φ = (∑ᶠ σ : Lab thetaGraph thetaColoringMV,
      entry (φ 0 rfl ≫ eqToHom (congrArg tensorList theta_signedColors_zero))
          ((σ ⟨0, rfl⟩, σ ⟨1, rfl⟩, σ ⟨2, rfl⟩) : Fin 2 × Fin 2 × Fin 2) *
        entry (φ 3 rfl ≫ eqToHom (congrArg tensorList theta_signedColors_three))
          ((σ ⟨0, rfl⟩, σ ⟨2, rfl⟩, σ ⟨1, rfl⟩) : Fin 2 × Fin 2 × Fin 2)) • 𝟙 (𝟙_ MV) := by
  rw [matVecRTOf_eval, stateSum_theta h1]

def thetaLabEquiv : Lab thetaGraph thetaColoringMV ≃ Fin 2 × Fin 2 × Fin 2 where
  toFun σ := (σ ⟨0, rfl⟩, σ ⟨1, rfl⟩, σ ⟨2, rfl⟩)
  invFun x h := if h.1 = 0 then x.1 else if h.1 = 1 then x.2.1 else x.2.2
  left_inv σ := funext fun ⟨h, hh⟩ => by
    fin_cases h <;> first | rfl | exact absurd hh (by decide)
  right_inv _ := rfl

theorem finsum_theta (F : Fin 2 × Fin 2 × Fin 2 → ℚ) :
    ∑ᶠ σ : Lab thetaGraph thetaColoringMV, F (σ ⟨0, rfl⟩, σ ⟨1, rfl⟩, σ ⟨2, rfl⟩) = ∑ q, F q := by
  have := Fintype.ofFinite (Lab thetaGraph thetaColoringMV)
  rw [finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv thetaLabEquiv _ _ fun _ => rfl

theorem matVecRTOf_theta_sum (h : M3Props) (h1 : M1Props)
    (φ : thetaGraph.Coupons thetaColoringMV) :
    (matVecRTOf h).eval thetaGraph thetaColoringMV φ = (∑ q : Fin 2 × Fin 2 × Fin 2,
      entry (φ 0 rfl ≫ eqToHom (congrArg tensorList theta_signedColors_zero)) q *
        entry (φ 3 rfl ≫ eqToHom (congrArg tensorList theta_signedColors_three))
          ((q.1, q.2.2, q.2.1) : Fin 2 × Fin 2 × Fin 2)) • 𝟙 (𝟙_ MV) := by
  rw [matVecRTOf_theta h h1]
  exact congrArg (· • 𝟙 (𝟙_ MV)) (finsum_theta (fun q =>
    entry (φ 0 rfl ≫ eqToHom (congrArg tensorList theta_signedColors_zero)) q *
      entry (φ 3 rfl ≫ eqToHom (congrArg tensorList theta_signedColors_three))
        ((q.1, q.2.2, q.2.1) : Fin 2 × Fin 2 × Fin 2)))

theorem matVecRTOf_theta_basis (h : M3Props) (h1 : M1Props)
    (φ : thetaGraph.Coupons thetaColoringMV) (a b : Fin 2 × Fin 2 × Fin 2)
    (hA : φ 0 rfl ≫ eqToHom (congrArg tensorList theta_signedColors_zero) =
      row (Y := tensorList [plane, plane, plane]) a)
    (hB : φ 3 rfl ≫ eqToHom (congrArg tensorList theta_signedColors_three) =
      row (Y := tensorList [(ᘁplane : MV), (ᘁplane : MV), (ᘁplane : MV)]) b) :
    (matVecRTOf h).eval thetaGraph thetaColoringMV φ =
      (if ((a.1, a.2.2, a.2.1) : Fin 2 × Fin 2 × Fin 2) = b then 1 else 0 : ℚ) • 𝟙 (𝟙_ MV) := by
  rw [matVecRTOf_theta_sum h h1, hA, hB]
  refine congrArg (· • 𝟙 (𝟙_ MV)) ?_
  show ∑ q : Fin 2 × Fin 2 × Fin 2, (if q = a then (1 : ℚ) else 0) *
    (if ((q.1, q.2.2, q.2.1) : Fin 2 × Fin 2 × Fin 2) = b then 1 else 0) = _
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem matVecRTOf_theta_one (h : M3Props) (h1 : M1Props)
    (φ : thetaGraph.Coupons thetaColoringMV)
    (hA : φ 0 rfl ≫ eqToHom (congrArg tensorList theta_signedColors_zero) =
      row (Y := tensorList [plane, plane, plane]) ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2))
    (hB : φ 3 rfl ≫ eqToHom (congrArg tensorList theta_signedColors_three) =
      row (Y := tensorList [(ᘁplane : MV), (ᘁplane : MV), (ᘁplane : MV)])
        ((0, 1, 0) : Fin 2 × Fin 2 × Fin 2)) :
    (matVecRTOf h).eval thetaGraph thetaColoringMV φ = (1 : ℚ) • 𝟙 (𝟙_ MV) := by
  rw [matVecRTOf_theta_basis h h1 φ _ _ hA hB, if_pos rfl]

theorem theta_idx (h : Fin 6) :
    (tensorList (thetaGraph.signedColors thetaColoringMV.color h)).I = (Fin 2 × Fin 2 × Fin 2) := by
  unfold signedColors
  rw [theta_minimalPeriod]
  fin_cases h <;> rfl

def thetaCoupon (a b : Fin 2 × Fin 2 × Fin 2) : thetaGraph.Coupons thetaColoringMV :=
  fun h _ => row (cast (theta_idx h).symm (if h = 0 then a else b))

theorem row_comp_eqToHom {L L' : List MV} (e : L = L') (x : (tensorList L).I) :
    row x ≫ eqToHom (congrArg tensorList e) =
      row (cast (congrArg (fun l : List MV => (tensorList l).I) e) x) := by
  subst e
  rw [eqToHom_refl, Category.comp_id]
  rfl

theorem thetaCoupon_zero (a b : Fin 2 × Fin 2 × Fin 2) :
    thetaCoupon a b 0 rfl ≫ eqToHom (congrArg tensorList theta_signedColors_zero) =
      row (Y := tensorList [plane, plane, plane]) a := by
  show row (cast (theta_idx 0).symm (if (0 : Fin 6) = 0 then a else b)) ≫ _ = _
  rw [row_comp_eqToHom theta_signedColors_zero, cast_cast, if_pos rfl]
  rfl

theorem thetaCoupon_three (a b : Fin 2 × Fin 2 × Fin 2) :
    thetaCoupon a b 3 rfl ≫ eqToHom (congrArg tensorList theta_signedColors_three) =
      row (Y := tensorList [(ᘁplane : MV), (ᘁplane : MV), (ᘁplane : MV)]) b := by
  show row (cast (theta_idx 3).symm (if (3 : Fin 6) = 0 then a else b)) ≫ _ = _
  rw [row_comp_eqToHom theta_signedColors_three, cast_cast, if_neg (by decide)]
  rfl

theorem matVecRTOf_theta_value (h : M3Props) (h1 : M1Props) :
    (matVecRTOf h).eval thetaGraph thetaColoringMV (thetaCoupon (0, 0, 1) (0, 1, 0)) =
      (1 : ℚ) • 𝟙 (𝟙_ MV) :=
  matVecRTOf_theta_one h h1 _ (thetaCoupon_zero _ _) (thetaCoupon_three _ _)

theorem matVecRTOf_theta_value_zero (h : M3Props) (h1 : M1Props) :
    (matVecRTOf h).eval thetaGraph thetaColoringMV (thetaCoupon (0, 0, 1) (0, 0, 1)) =
      (0 : ℚ) • 𝟙 (𝟙_ MV) := by
  rw [matVecRTOf_theta_basis h h1 _ _ _ (thetaCoupon_zero _ _) (thetaCoupon_three _ _),
    if_neg (by decide)]

end MatVecM4

section MatVecJoin

open CategoryTheory MonoidalCategory SphericalGraph
open scoped Canon.Models.MatVec
open Canon.Models.MatVecStateSum Canon.Models.MatVec

theorem dartsFromRotationSymm : DartsFromRotationSymm := fun Γ s => dartsFrom_symm Γ s

theorem dartsFromRemoval : DartsFromRemoval := fun Γ Γ' i a _ _ _ _ hR h ha hb =>
  dartsFrom_of_removal Γ Γ' i a hR.1 (fun h => (hR.2.2.2 h).2.2.1) h ha hb

theorem dartsFromMerge : DartsFromMerge := fun Γ Γ' i a _ _ _ _ s' hR hnc hs' =>
  dartsFrom_merge Γ Γ' i a hR.1 hR.2.1 (fun h => (hR.2.2.2 h).2.2.1) hnc s' hs'

theorem dropLast_dropLast_append {α : Type} (L : List α) (x y : α) :
    (L ++ [x, y]).dropLast.dropLast = L := by
  rw [show [x, y] = [x] ++ [y] from rfl, ← List.append_assoc, List.dropLast_concat,
    List.dropLast_concat]

theorem dartsFromLoop : DartsFromLoop := fun Γ Γ' i a _ _ _ _ s' hR hra hrb hs' => by
  rw [dartsFrom_loop Γ Γ' i a hR.1 (fun h => (hR.2.2.2 h).2.2.1) hra hrb s' hs',
    dropLast_dropLast_append]

theorem m2Props : M2Props :=
  ⟨dartsFromNeNil, dartsFromRotationSymm, dartsFromRemoval, dartsFromMerge, dartsFromLoop⟩

theorem restEq : RestEq :=
  restEq_of entryEqToHom couponEntryEq legObjRemoval dartsIdxRestrict dartsFromRemoval

theorem lawFlower : LawFlower :=
  lawFlower_of entryEqToHom scalCompCap couponEntryEq legCapTrue legCapFalse restEq

theorem lawSegment : LawSegment :=
  lawSegment_of entryEqToHom scalCompositionMapNil couponEntryEq restEq

theorem m3Props : M3Props :=
  ⟨lawEmpty, lawRotate_of m0Props m1Props m2Props, lawContract_of m0Props m1Props m2Props,
    lawLoop_of m0Props m1Props m2Props, lawFlower, lawSegment⟩

def matVecRT : RTEvaluation MV ℚ mvPivot := matVecRTOf m3Props

theorem matVecRT_eval {H : Type} [Finite H] (Γ : SphericalGraph H) (c : Γ.Coloring MV)
    (φ : Γ.Coupons c) : matVecRT.eval Γ c φ = stateSum Γ c φ • 𝟙 (𝟙_ MV) := rfl

theorem flowerTwo : FlowerTwo := flowerTwo_of m3Props

theorem matVecRT_flower_plane
    (φ : flowerGraph.Coupons (flowerColoring Canon.Models.MatVec.plane))
    (hφ : φ true rfl ≫ eqToHom (congrArg tensorList (flower_signedColors plane)) =
      legCup mvPivot plane true) :
    matVecRT.eval flowerGraph (flowerColoring plane) φ = (2 : ℚ) • 𝟙 (𝟙_ MV) :=
  matVecRTOf_flower_plane m3Props φ hφ

theorem matVecRT_segment (X : MV) (φ : segmentGraph.Coupons (segmentColoring X)) :
    matVecRT.eval segmentGraph (segmentColoring X) φ =
      (∑ x : X.I,
        entry (φ true rfl ≫ eqToHom (congrArg tensorList (segment_signedColors_true X))) x *
        entry (φ false rfl ≫ eqToHom (congrArg tensorList (segment_signedColors_false X))) x) •
        𝟙 (𝟙_ MV) :=
  matVecRTOf_segment m3Props m0Props X φ

theorem matVecRT_theta_sum (φ : thetaGraph.Coupons thetaColoringMV) :
    matVecRT.eval thetaGraph thetaColoringMV φ = (∑ q : Fin 2 × Fin 2 × Fin 2,
      entry (φ 0 rfl ≫ eqToHom (congrArg tensorList theta_signedColors_zero)) q *
        entry (φ 3 rfl ≫ eqToHom (congrArg tensorList theta_signedColors_three))
          ((q.1, q.2.2, q.2.1) : Fin 2 × Fin 2 × Fin 2)) • 𝟙 (𝟙_ MV) :=
  matVecRTOf_theta_sum m3Props m1Props φ

theorem matVecRT_theta_value :
    matVecRT.eval thetaGraph thetaColoringMV (thetaCoupon (0, 0, 1) (0, 1, 0)) =
      (1 : ℚ) • 𝟙 (𝟙_ MV) :=
  matVecRTOf_theta_value m3Props m1Props

theorem matVecRT_theta_value_zero :
    matVecRT.eval thetaGraph thetaColoringMV (thetaCoupon (0, 0, 1) (0, 0, 1)) =
      (0 : ℚ) • 𝟙 (𝟙_ MV) :=
  matVecRTOf_theta_value_zero m3Props m1Props

end MatVecJoin

end SphericalGraph.MatVecRT

end

end

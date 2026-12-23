/-
Maps that pass strands, and their passage through a map with crossed bent legs.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.CornerClose
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Transpose

/-!
# Passing strands

A map `X ⊗ U ⟶ M ⊗ U'` passes a strand `P` to a map `X ⊗ (P ⊗ U) ⟶ M ⊗ (P ⊗ U')`, naturally.
If a map of two lines moves a map on the first line to the same map passed to the second, then
the map with its second legs bent and crossed moves it to the bent map passed to the dual line.

## Main definitions

* `FieldTheoryResults.Orbifold.passStrand`: the passed map.
* `FieldTheoryResults.Orbifold.bentPast`: a map beside a line, bent onto the dual line.

## Main results

* `FieldTheoryResults.Orbifold.crossClose_transfer`: the passage through the crossed legs.
-/

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (ov : Bool)
  {X M P Q U U' R : C}

/-- A map passing the strand `P`. -/
def passStrand (P : C) (Φ : X ⊗ U ⟶ M ⊗ U') : X ⊗ (P ⊗ U) ⟶ M ⊗ (P ⊗ U') :=
  (α_ X P U).inv ≫ (crossLeftwards ov P X).hom ▷ U ≫ (α_ P X U).hom ≫ P ◁ Φ ≫
    (α_ P M U').inv ≫ (crossLeftwards ov P M).inv ▷ U' ≫ (α_ M P U').hom

/-- A map of the second factor before a passed map. -/
theorem whiskerLeft_passStrand (f : R ⟶ U) (Φ : X ⊗ U ⟶ M ⊗ U') :
    X ◁ P ◁ f ≫ passStrand ov P Φ = passStrand ov P (X ◁ f ≫ Φ) := by
  simp only [passStrand, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc]

/-- A map of the second factor after a passed map. -/
theorem passStrand_whiskerLeft (f : U' ⟶ R) (Φ : X ⊗ U ⟶ M ⊗ U') :
    passStrand ov P Φ ≫ M ◁ P ◁ f = passStrand ov P (Φ ≫ M ◁ f) := by
  simp only [passStrand, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right]

/-- A passed map is natural in the strand. -/
theorem passStrand_natural (f : P ⟶ Q) (Φ : X ⊗ U ⟶ M ⊗ U') :
    X ◁ f ▷ U ≫ passStrand ov Q Φ = passStrand ov P Φ ≫ M ◁ f ▷ U' := by
  have hM : (crossLeftwards ov P M).inv ≫ M ◁ f = f ▷ M ≫ (crossLeftwards ov Q M).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, crossLeftwards_naturality]
  simp only [passStrand, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    crossLeftwards_naturality, comp_whiskerRight_assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc (f ▷ M), ← hM, comp_whiskerRight_assoc,
    associator_naturality_middle]

/-- Passing two strands is passing their product. -/
theorem passStrand_passStrand (Φ : X ⊗ U ⟶ M ⊗ U') :
    passStrand ov P (passStrand ov Q Φ) =
      X ◁ (α_ P Q U).inv ≫ passStrand ov (P ⊗ Q) Φ ≫ M ◁ (α_ P Q U').hom := by
  have hM : (crossLeftwards ov (P ⊗ Q) M).inv = (α_ P Q M).hom ≫
      P ◁ (crossLeftwards ov Q M).inv ≫ (α_ P M Q).inv ≫ (crossLeftwards ov P M).inv ▷ Q ≫
        (α_ M P Q).hom := by
    rw [← cancel_epi (crossLeftwards ov (P ⊗ Q) M).hom, Iso.hom_inv_id, crossLeftwards_tensor]
    simp
  simp only [passStrand, crossLeftwards_tensor, hM]
  monoidal

/-- A passed map and a map of the strands passed. -/
theorem passStrand_passStrand_natural (f : P ⊗ Q ⟶ P ⊗ Q) (Φ : X ⊗ U ⟶ M ⊗ U') :
    X ◁ ((α_ P Q U).inv ≫ f ▷ U ≫ (α_ P Q U).hom) ≫ passStrand ov P (passStrand ov Q Φ) =
      passStrand ov P (passStrand ov Q Φ) ≫
        M ◁ ((α_ P Q U').inv ≫ f ▷ U' ≫ (α_ P Q U').hom) := by
  rw [passStrand_passStrand]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    MonoidalCategory.whiskerLeft_hom_inv_assoc]
  rw [reassoc_of% passStrand_natural ov f Φ]

/-- The strand crosses back over a passed map. -/
theorem passStrand_cross (Φ : X ⊗ U ⟶ M ⊗ U') :
    passStrand ov P Φ ≫ M ◁ (crossLeftwards ov P U').inv =
      X ◁ (crossLeftwards ov P U).inv ≫ (α_ X U P).inv ≫ Φ ▷ P ≫ (α_ M U' P).hom := by
  have hn := crossLeftwards_natural_snd ov P Φ
  have hp : ∀ V W : C, (crossLeftwards ov P (V ⊗ W)).hom = (α_ V W P).hom ≫
      V ◁ (crossLeftwards ov P W).hom ≫ (α_ V P W).inv ≫ (crossLeftwards ov P V).hom ▷ W ≫
        (α_ P V W).hom := fun V W => DefectTQFT.crossLeftwards_pair ov P V W
  rw [hp, hp] at hn
  rw [← cancel_epi ((α_ X U P).hom ≫ X ◁ (crossLeftwards ov P U).hom),
    ← cancel_mono (M ◁ (crossLeftwards ov P U').hom ≫ (α_ M P U').inv ≫
      (crossLeftwards ov P M).hom ▷ U' ≫ (α_ P M U').hom)]
  simp only [passStrand, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.inv_hom_id, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, id_whiskerRight]
  rw [hn]
  simp

section Close

variable [RightRigidCategory C] {T : C}

/-- A map beside a line, bent onto the dual line. -/
def bentPast (g : T ⊗ X ⟶ T ⊗ M) : X ⊗ (Tᘁ : C) ⟶ M ⊗ (Tᘁ : C) :=
  (crossLeftwards ov (Tᘁ : C) X).hom ≫
    transpose T (Tᘁ : C) ((crossLeftwards ov T X).hom ≫ g)

/-- A map on the line after a cup is the bent map after it, passed. -/
theorem cup_bentPast (g : T ⊗ X ⟶ T ⊗ M) :
    X ◁ η_ T (Tᘁ : C) ≫ (α_ X T (Tᘁ : C)).inv ≫
        ((crossLeftwards ov T X).hom ≫ g ≫ (crossLeftwards ov T M).inv) ▷ (Tᘁ : C) ≫
          (α_ M T (Tᘁ : C)).hom =
      X ◁ η_ T (Tᘁ : C) ≫ passStrand ov T (bentPast ov g) := by
  let f := (crossLeftwards ov T X).hom ≫ g
  have z : η_ T (Tᘁ : C) ▷ X ≫ (α_ T (Tᘁ : C) X).hom ≫ T ◁ transpose T (Tᘁ : C) f =
      (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ η_ T (Tᘁ : C) ≫ (α_ X T (Tᘁ : C)).inv ≫
        f ▷ (Tᘁ : C) ≫ (α_ T M (Tᘁ : C)).hom := by
    simp only [transpose]
    calc
      _ = 𝟙 _ ⊗≫ (η_ T (Tᘁ : C) ▷ (X ⊗ 𝟙_ C) ≫ (T ⊗ (Tᘁ : C)) ◁ (X ◁ η_ T (Tᘁ : C))) ⊗≫
          T ◁ (Tᘁ : C) ◁ f ▷ (Tᘁ : C) ⊗≫
            T ◁ ε_ T (Tᘁ : C) ▷ (M ⊗ (Tᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ X ◁ η_ T (Tᘁ : C) ⊗≫
          (η_ T (Tᘁ : C) ▷ ((X ⊗ T) ⊗ (Tᘁ : C)) ≫ (T ⊗ (Tᘁ : C)) ◁ (f ▷ (Tᘁ : C))) ⊗≫
            T ◁ ε_ T (Tᘁ : C) ▷ (M ⊗ (Tᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ η_ T (Tᘁ : C) ⊗≫ f ▷ (Tᘁ : C) ⊗≫
          (η_ T (Tᘁ : C) ▷ T ⊗≫ T ◁ ε_ T (Tᘁ : C)) ▷ (M ⊗ (Tᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  symm
  simp only [passStrand, bentPast, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← cancel_epi (ρ_ X).inv]
  calc
    _ = ((ρ_ X).inv ≫ (X ◁ η_ T (Tᘁ : C) ≫ (α_ X T (Tᘁ : C)).inv ≫
          (crossLeftwards ov T X).hom ▷ (Tᘁ : C) ≫ (α_ T X (Tᘁ : C)).hom)) ≫
        T ◁ (crossLeftwards ov (Tᘁ : C) X).hom ≫ T ◁ transpose T (Tᘁ : C) f ≫
          (α_ T M (Tᘁ : C)).inv ≫ (crossLeftwards ov T M).inv ▷ (Tᘁ : C) ≫
            (α_ M T (Tᘁ : C)).hom := by simp [f]
    _ = (λ_ X).inv ≫ (η_ T (Tᘁ : C) ▷ X ≫ (α_ T (Tᘁ : C) X).hom ≫
          T ◁ transpose T (Tᘁ : C) f) ≫ (α_ T M (Tᘁ : C)).inv ≫
          (crossLeftwards ov T M).inv ▷ (Tᘁ : C) ≫ (α_ M T (Tᘁ : C)).hom := by
      rw [cup_pass]
      simp
    _ = _ := by rw [z]; simp [f]

/-- A map of two lines that moves a map beside the first to the second moves it, with its
second legs bent and crossed, to the bent map beside the dual. -/
theorem crossClose_transfer (θ : 𝟭 C ≅ 𝟭 C) (v : T ⊗ T ⟶ T ⊗ T) {g : T ⊗ X ⟶ T ⊗ M}
    {K : X ⊗ T ⟶ M ⊗ T}
    (hK : K = (crossLeftwards ov T X).hom ≫ g ≫ (crossLeftwards ov T M).inv)
    (h : X ◁ v ≫ (α_ X T T).inv ≫ K ▷ T ≫ (α_ M T T).hom = passStrand ov T K ≫ M ◁ v) :
    X ◁ crossClose ov θ v ≫ (α_ X T (Tᘁ : C)).inv ≫ K ▷ (Tᘁ : C) ≫ (α_ M T (Tᘁ : C)).hom =
      X ◁ crossClose ov θ v ≫ passStrand ov T (bentPast ov g) := by
  let S : C := (Tᘁ : C)
  let K' : X ⊗ (T ⊗ S) ⟶ M ⊗ (T ⊗ S) := (α_ X T S).inv ≫ K ▷ S ≫ (α_ M T S).hom
  let v' : T ⊗ (T ⊗ S) ⟶ T ⊗ (T ⊗ S) := (α_ T T S).inv ≫ v ▷ S ≫ (α_ T T S).hom
  let x : T ⊗ (T ⊗ S) ⟶ T ⊗ (S ⊗ T) := T ◁ (crossLeftwards ov T S).inv
  let m : T ⊗ 𝟙_ C ⟶ T ⊗ (S ⊗ T) := T ◁ η_ T S ≫ v' ≫ x
  let G : X ⊗ (T ⊗ S) ⟶ M ⊗ (T ⊗ S) := passStrand ov T (bentPast ov g)
  have hP : passStrand ov T K' =
      X ◁ (α_ T T S).inv ≫ (α_ X (T ⊗ T) S).inv ≫ passStrand ov T K ▷ S ≫
        (α_ M (T ⊗ T) S).hom ≫ M ◁ (α_ T T S).hom := by
    simp only [K', passStrand]
    monoidal
  have h' : X ◁ v' ≫ (α_ X T (T ⊗ S)).inv ≫ K ▷ (T ⊗ S) ≫ (α_ M T (T ⊗ S)).hom =
      passStrand ov T K' ≫ M ◁ v' := by
    calc
      _ = X ◁ (α_ T T S).inv ≫ (α_ X (T ⊗ T) S).inv ≫
          (X ◁ v ≫ (α_ X T T).inv ≫ K ▷ T ≫ (α_ M T T).hom) ▷ S ≫
            (α_ M (T ⊗ T) S).hom ≫ M ◁ (α_ T T S).hom := by simp only [v']; monoidal
      _ = _ := by rw [h, hP]; simp only [v']; monoidal
  have e₁ : X ◁ T ◁ η_ T S ≫ passStrand ov T K' =
      X ◁ T ◁ η_ T S ≫ passStrand ov T G := by
    rw [whiskerLeft_passStrand, whiskerLeft_passStrand]
    simp only [K', G, hK]
    rw [cup_bentPast]
  have e₂ : X ◁ v' ≫ passStrand ov T G = passStrand ov T G ≫ M ◁ v' :=
    passStrand_passStrand_natural ov v (bentPast ov g)
  have e₃ : passStrand ov T G ≫ M ◁ x = X ◁ x ≫
      passStrand ov T ((α_ X S T).inv ≫ bentPast ov g ▷ T ≫ (α_ M S T).hom) := by
    simp only [x, G]
    rw [passStrand_whiskerLeft, whiskerLeft_passStrand, passStrand_cross]
  have key : X ◁ m ≫ (α_ X T (S ⊗ T)).inv ≫ K ▷ (S ⊗ T) ≫ (α_ M T (S ⊗ T)).hom =
      X ◁ m ≫ passStrand ov T ((α_ X S T).inv ≫ bentPast ov g ▷ T ≫ (α_ M S T).hom) := by
    have ex : X ◁ x ≫ (α_ X T (S ⊗ T)).inv ≫ K ▷ (S ⊗ T) ≫ (α_ M T (S ⊗ T)).hom =
        (α_ X T (T ⊗ S)).inv ≫ K ▷ (T ⊗ S) ≫ (α_ M T (T ⊗ S)).hom ≫ M ◁ x := by
      simp only [x]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        associator_naturality_right]
    simp only [m, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [ex, reassoc_of% h', reassoc_of% e₁, ← reassoc_of% e₂, e₃]
  have hc : ∀ Ψ : X ⊗ (T ⊗ S) ⟶ M ⊗ (T ⊗ S),
      X ◁ crossClose ov θ v ≫ Ψ = 𝟙 _ ⊗≫ (X ◁ m ≫ X ◁ (α_ T S T).inv ≫ (α_ X (T ⊗ S) T).inv ≫
          Ψ ▷ T ≫ (α_ M (T ⊗ S) T).hom ≫ M ◁ (α_ T S T).hom) ▷ S ⊗≫
        M ◁ (T ◁ (S ◁ evaluationTwisted θ T)) ⊗≫ 𝟙 _ := by
    intro Ψ
    symm
    calc
      _ = 𝟙 _ ⊗≫ X ◁ m ▷ S ⊗≫
          (Ψ ▷ (T ⊗ S) ≫ (M ⊗ (T ⊗ S)) ◁ evaluationTwisted θ T) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ X ◁ m ▷ S ⊗≫ X ◁ ((T ⊗ S) ◁ evaluationTwisted θ T) ⊗≫ Ψ ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by simp only [m, v', x, S, crossClose]; monoidal
  rw [hc, hc]
  refine congrArg (fun z => (𝟙 (X ⊗ (T ⊗ S)) ⊗≫ z ▷ S ⊗≫
    M ◁ (T ◁ (S ◁ evaluationTwisted θ T)) ⊗≫ 𝟙 (M ⊗ (T ⊗ S)))) ?_
  calc
    _ = X ◁ m ≫ (α_ X T (S ⊗ T)).inv ≫ K ▷ (S ⊗ T) ≫ (α_ M T (S ⊗ T)).hom := by
      simp only [S]; monoidal
    _ = _ := by rw [key]; simp only [passStrand, S]; monoidal

end Close

end FieldTheoryResults.Orbifold

end

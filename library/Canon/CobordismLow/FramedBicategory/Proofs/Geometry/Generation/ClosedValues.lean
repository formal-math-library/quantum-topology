import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.CurveFramingIso
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetClosed
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.BirthDeath
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.Circles
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.Exchange
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.Tube
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.TurnUnique
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.Completeness
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.ModelCircle

/-!
# Generation of closed framed cells from standard values

A property of closed framed cells kept by vertical composition and juxtaposition holds of every
cell from the empty bordism to standard circles if it holds of the rotations of standard circles,
of one birth, one death and one exchange of each pair of circles, and of all cells over a pair of
pants. Indeed tubes are rotations, as states have neither automorphisms over identifications nor
two numbers of turns, and for the same reason births and deaths are unique.

## Main results

* `CobordismLow.FramedModel.eq_rotationHom_of_oriented`: tubes are rotations.
* `CobordismLow.FramedModel.eq_and_heq_of_birth`, `CobordismLow.FramedModel.eq_and_heq_of_death`.
* `CobordismLow.FramedModel.generates_of_values`: generation.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.Bord2 SymmetricMonoidalBicategoryData
open scoped MonObj ComonObj

noncomputable section

namespace CobordismLow.FramedModel

/-- A class between states over an identification joins equal numbers of turns and is the
identity. -/
theorem eq_and_heq_id_of_strip {m n : ℤ} (j : stateTurn m ⟶ stateTurn n)
    (hj : FramedTwoCell.oriented j =
      eqToHom ((oriented_stateTurn m).trans (oriented_stateTurn n).symm)) :
    m = n ∧ HEq j (𝟙 (stateTurn m)) := by
  obtain rfl := eq_of_hom_stateTurn j hj
  exact ⟨rfl, heq_of_eq (FramedTwoCell.eq_id_of_oriented (reachesEnds_stateTurn m) j
    (by rw [hj, eqToHom_refl]))⟩

/-- A tube between standard circles is a rotation. -/
theorem eq_rotationHom_of_oriented {m n : ℤ} (θ : circleTurn m ⟶ circleTurn n)
    {h : (circleTurn m).oriented = (circleTurn n).oriented}
    (hθ : FramedTwoCell.oriented θ = eqToHom h) :
    m = n ∧ ∃ k, HEq θ (FramedBordism.rotationHom rfl rfl (circleTurn m) k) := by
  obtain ⟨k, j, -, hj, rfl⟩ := exists_eq_rotation_comp_strip θ hθ
  obtain ⟨rfl, hj'⟩ := eq_and_heq_id_of_strip j hj
  refine ⟨rfl, k, heq_of_eq ?_⟩
  rw [eq_of_heq hj', FramedTwoCell.id_whiskerRight]
  exact Category.comp_id _

/-- Two births of standard circles are equal. -/
theorem eq_and_heq_of_birth {m n : ℤ}
    (θ : FramedBordism.id FramedPoints.empty ⟶ circleTurn m)
    (θ' : FramedBordism.id FramedPoints.empty ⟶ circleTurn n)
    (hθ : HEq (FramedTwoCell.oriented θ) (circleBirth (1 : ℤˣ)))
    (hθ' : HEq (FramedTwoCell.oriented θ') (circleBirth (1 : ℤˣ))) : m = n ∧ HEq θ θ' := by
  obtain ⟨j, _, hj, rfl⟩ := exists_eq_leftUnit_comp (n := m) θ hθ
  obtain ⟨j', _, hj', rfl⟩ := exists_eq_leftUnit_comp (n := n) θ' hθ'
  have h : FramedTwoCell.oriented (inv j ≫ j') =
      eqToHom ((oriented_stateTurn m).trans (oriented_stateTurn n).symm) := by
    have e : FramedTwoCell.oriented j ≫ FramedTwoCell.oriented (inv j ≫ j') =
        FramedTwoCell.oriented j' := (FramedTwoCell.oriented_vcomp j _).symm.trans
      (congrArg FramedTwoCell.oriented (IsIso.hom_inv_id_assoc j j'))
    rw [hj, hj', eqToHom_comp_iff] at e
    rw [e, eqToHom_trans]
  obtain ⟨rfl, he⟩ := eq_and_heq_id_of_strip (m := m) (n := n) (inv j ≫ j') h
  refine ⟨rfl, heq_of_eq ?_⟩
  have : inv j ≫ j' = 𝟙 (stateArrow m) := eq_of_heq he
  rw [IsIso.inv_comp_eq, Category.comp_id] at this
  rw [this]

/-- Two deaths of standard circles are equal. -/
theorem eq_and_heq_of_death {m n : ℤ}
    (θ : circleTurn m ⟶ FramedBordism.id FramedPoints.empty)
    (θ' : circleTurn n ⟶ FramedBordism.id FramedPoints.empty)
    (hθ : HEq (FramedTwoCell.oriented θ) (circleDeath (1 : ℤˣ)))
    (hθ' : HEq (FramedTwoCell.oriented θ') (circleDeath (1 : ℤˣ))) : m = n ∧ HEq θ θ' := by
  obtain ⟨j, _, hj, rfl⟩ := exists_eq_comp_rightCounit (n := m) θ hθ
  obtain ⟨j', _, hj', rfl⟩ := exists_eq_comp_rightCounit (n := n) θ' hθ'
  have h : FramedTwoCell.oriented (j ≫ inv j') =
      eqToHom ((oriented_stateTurn m).trans (oriented_stateTurn n).symm) := by
    have e : FramedTwoCell.oriented (j ≫ inv j') ≫ FramedTwoCell.oriented j' =
        FramedTwoCell.oriented j := (FramedTwoCell.oriented_vcomp _ j').symm.trans
      (congrArg FramedTwoCell.oriented ((Category.assoc j (inv j') j').trans (by simp)))
    rw [hj, hj', comp_eqToHom_iff] at e
    rw [e, eqToHom_trans]
  obtain ⟨rfl, he⟩ := eq_and_heq_id_of_strip (m := m) (n := n) (j ≫ inv j') h
  refine ⟨rfl, heq_of_eq ?_⟩
  have : j ≫ inv j' = 𝟙 (stateArrow m) := eq_of_heq he
  rw [IsIso.comp_inv_eq, Category.id_comp] at this
  rw [this]

/-- The oriented circle. -/
abbrev orientedCircle : (unit : BordismPoints ℤˣ) ⟶ unit :=
  (Oriented.pointCellData (1 : ℤˣ)).circle

/-- The pair of pants and the birth of a circle. -/
abbrev orientedCircleMonObj : MonObj orientedCircle :=
  (Oriented.pointCellData (1 : ℤˣ)).circleMonObj (Oriented.isCoherent_pointCellData 1)

/-- The pair of pants and the death of a circle. -/
abbrev orientedCircleComonObj : ComonObj orientedCircle :=
  (Oriented.pointCellData (1 : ℤˣ)).circleComonObj (Oriented.isCoherent_pointCellData 1)

attribute [local instance] orientedCircleMonObj orientedCircleComonObj

/-- Under every standard circle lies the oriented circle. -/
theorem closedOriented_obj_circleTurn_eq (n : ℤ) :
    closedOriented.obj (circleTurn n) = orientedCircle :=
  closedOriented_obj_circleTurn n

/-- A property of closed framed cells kept by composition and juxtaposition holds of all cells
from the empty bordism to standard circles if it holds of the identity, of the rotations, of a
birth, a death and the exchanges, and of all cells over the pairs of pants. -/
theorem generates_of_values
    (G : ∀ {P Q : FramedBordism FramedPoints.empty FramedPoints.empty}, (P ⟶ Q) → Prop)
    (hvcomp : ∀ {P Q R : FramedBordism FramedPoints.empty FramedPoints.empty} (x : P ⟶ Q)
      (y : Q ⟶ R), G x → G y → G (x ≫ y))
    (hhcomp : ∀ {P P' Q Q' : FramedBordism FramedPoints.empty FramedPoints.empty} (x : P ⟶ P')
      (y : Q ⟶ Q'), G x → G y →
        G ((FramedTwoCell.whiskerRight x Q).vcomp (FramedTwoCell.whiskerLeft P' y) :
          P.comp Q ⟶ P'.comp Q'))
    (hid : G (𝟙 (FramedBordism.id FramedPoints.empty)))
    (hrot : ∀ n k, G (FramedBordism.rotationHom rfl rfl (circleTurn n) k))
    (hbirth : ∃ (a : ℤ) (θ : FramedBordism.id FramedPoints.empty ⟶ circleTurn a),
      HEq (FramedTwoCell.oriented θ) (circleBirth (1 : ℤˣ)) ∧ G θ)
    (hdeath : ∃ (a : ℤ) (θ : circleTurn a ⟶ FramedBordism.id FramedPoints.empty),
      HEq (FramedTwoCell.oriented θ) (circleDeath (1 : ℤˣ)) ∧ G θ)
    (hbraid : ∀ x y, ∃ v : (circleTurn x).comp (circleTurn y) ≅
        (circleTurn y).comp (circleTurn x), G v.hom ∧
      closedOriented.map v.hom =
        eqToHom (by rw [closedOriented_obj_comp, closedOriented_obj_circleTurn_eq,
          closedOriented_obj_circleTurn_eq]) ≫ (β_ orientedCircle orientedCircle).hom ≫
          eqToHom (by rw [closedOriented_obj_comp, closedOriented_obj_circleTurn_eq,
            closedOriented_obj_circleTurn_eq]))
    (hproduct : ∀ x y z (θ : (circleTurn x).comp (circleTurn y) ⟶ circleTurn z),
      closedOriented.map θ =
        eqToHom (by rw [closedOriented_obj_comp, closedOriented_obj_circleTurn_eq,
          closedOriented_obj_circleTurn_eq]) ≫ μ[orientedCircle] ≫
          eqToHom (closedOriented_obj_circleTurn_eq z).symm → G θ)
    (hcoproduct : ∀ x y z (θ : circleTurn x ⟶ (circleTurn y).comp (circleTurn z)),
      closedOriented.map θ = eqToHom (closedOriented_obj_circleTurn_eq x) ≫ Δ[orientedCircle] ≫
        eqToHom (by rw [closedOriented_obj_comp, closedOriented_obj_circleTurn_eq,
          closedOriented_obj_circleTurn_eq]) → G θ)
    {l : List ℤ} (θ : FramedBordism.id FramedPoints.empty ⟶ composeList circleTurn l) : G θ := by
  have hheq : ∀ {P Q : FramedBordism FramedPoints.empty FramedPoints.empty} (x : P ⟶ Q),
      HEq (closedOriented.map x) (FramedTwoCell.oriented x) := fun x ↦
    (underlies_orientedEnds_map _ x).heq_oriented
  have tube : ∀ x y (θ : circleTurn x ⟶ circleTurn y), closedOriented.map θ =
      eqToHom ((closedOriented_obj_circleTurn_eq x).trans
        (closedOriented_obj_circleTurn_eq y).symm) → G θ := by
    intro x y θ hθ
    have hu := underlies_orientedEnds_map FramedPoints.orientedPoints_empty θ
    have hu' : FramedTwoCell.Underlies θ (eqToHom ((closedOriented_obj_circleTurn_eq x).trans
        (closedOriented_obj_circleTurn_eq y).symm)) := hθ ▸ hu
    have ho : (circleTurn x).oriented = (circleTurn y).oriented :=
      (oriented_circleTurn x).trans (oriented_circleTurn y).symm
    obtain ⟨rfl, k, hk⟩ := eq_rotationHom_of_oriented θ (h := ho)
      (eq_of_heq (hu'.heq_oriented.symm.trans ((eqToHom_heq_id_dom _ _ _).trans
        (((FramedTwoCell.Underlies.id (underlies_orientedEnds_obj _ (circleTurn x))).heq_oriented
          |>.trans (heq_of_eq (FramedTwoCell.oriented_id _))).trans
            (eqToHom_heq_id_dom _ _ ho).symm))))
    rw [eq_of_heq hk]
    exact hrot x k
  have birth : ∀ x (θ : FramedBordism.id FramedPoints.empty ⟶ circleTurn x),
      closedOriented.map θ = eqToHom (orientedEnds_obj_id _) ≫ η[orientedCircle] ≫
        eqToHom (closedOriented_obj_circleTurn_eq x).symm → G θ := by
    intro x θ hθ
    obtain ⟨a, θ₀, h₀, hG⟩ := hbirth
    obtain ⟨rfl, he⟩ := eq_and_heq_of_birth θ θ₀ ((hheq θ).symm.trans
      ((heq_of_eq hθ).trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)))) h₀
    rwa [eq_of_heq he]
  have death : ∀ x (θ : circleTurn x ⟶ FramedBordism.id FramedPoints.empty),
      closedOriented.map θ = eqToHom (closedOriented_obj_circleTurn_eq x) ≫
        ε[orientedCircle] ≫ eqToHom (orientedEnds_obj_id _).symm → G θ := by
    intro x θ hθ
    obtain ⟨a, θ₀, h₀, hG⟩ := hdeath
    obtain ⟨rfl, he⟩ := eq_and_heq_of_death θ θ₀ ((hheq θ).symm.trans
      ((heq_of_eq hθ).trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)))) h₀
    rwa [eq_of_heq he]
  have empty : ∀ θ : FramedBordism.id FramedPoints.empty ⟶ FramedBordism.id FramedPoints.empty,
      closedOriented.map θ = 𝟙 _ → G θ := by
    intro θ hθ
    rw [FramedTwoCell.eq_id_of_oriented (fun p hp ↦
      absurd (show p.2.2 ∈ (∅ : Finset Ambient) from hp) (Finset.notMem_empty _)) θ
      (eq_of_heq ((hheq θ).symm.trans ((heq_of_eq hθ).trans
        ((FramedTwoCell.Underlies.id (underlies_orientedEnds_obj _ _)).heq_oriented.trans
          (heq_of_eq (FramedTwoCell.oriented_id _))))))]
    exact hid
  have hF : IsShadow closedOriented circleTurn orientedCircle :=
    ⟨orientedEnds_obj_id _, closedOriented_obj_comp, closedOriented_obj_circleTurn_eq⟩
  have hG : GenerationData closedOriented circleTurn orientedCircle G :=
    generationData_of_atoms G closedOriented_obj_circleTurn_eq
      (fun N hN ↦ exists_circleTurn_orientedEnds _ N
        (hN.trans (closedOriented_obj_circleTurn_eq 0).symm)) hvcomp hhcomp empty tube
      birth death hproduct hcoproduct
      (generated_exchange hF G hvcomp
        (fun θ f g h h₁ h₂ ↦ of_factor_orientedEnds _ rfl G hhcomp θ f g h h₁ h₂) tube hbraid)
  have := Oriented.connectedSpace_circle_pointCellData (1 : ℤˣ)
  have := (Oriented.pointCellData (1 : ℤˣ)).isFrobeniusObj_circle
    (Oriented.isCoherent_pointCellData 1)
  have := (Oriented.pointCellData (1 : ℤˣ)).isCommMonObj_circle
    (Oriented.isCoherent_pointCellData 1)
  exact hG.generates (fun x ↦ MooreBordism.exists_word_eval_eq x) θ

end CobordismLow.FramedModel

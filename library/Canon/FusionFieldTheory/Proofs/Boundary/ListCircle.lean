/-
The circle in theories of lists.
-/
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.Snake
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ListDuality
import Canon.Lemmas.FusionFieldTheory.Boundary.CircleIndependence
import Canon.FusionFieldTheory.Proofs.Boundary.ListTensor
import Canon.Lemmas.Grothendieck.Fusion
import Canon.Lemmas.TensorCat.LeftRightDual
import Canon.Lemmas.HigherCat.EdgeClass
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The circle in theories of lists

In the homotopy category of a symmetric monoidal Segal space the value of the cap is the
evaluation of an exact pairing, and the zigzag of a cup with the cap is the straight component
itself: so the value of the cup is the coevaluation up to the braiding.

## Main results

* `FusionFieldTheory.Boundary.arrowClass_degenerate`: degenerate families give identities.
* `FusionFieldTheory.Boundary.exists_exactPairing_cupPairing`: cup and cap are duality data.
* `FusionFieldTheory.Boundary.exists_middle_iso`: cup and cap against any exact pairing.
-/

open CategoryTheory MonoidalCategory HigherCat Simplicial Opposite
open CobordismLow.DimensionOne CobordismLow.DimensionOne.Lists CobordismLow.DimensionOne.Labels
open CobordismLow.DimensionTwo.DualPart (cupFamily)

noncomputable section

namespace FusionFieldTheory.Boundary

variable {a b c : Name}

/-- The cup starts in the family without components. -/
theorem cup_face_one (hbc : b ≠ c) :
    (cupFamily hbc).pull some (faceLevels 0 1) = Family.empty 1 0 :=
  Family.pull_ofVec_eq_empty (Fin.forall_fin_one.2 rfl)

/-- The two points at the end of the cup, the downward one first. -/
abbrev cupPoints (hcb : c ≠ b) : Family 2 0 :=
  (capPoints hcb).pull (labelMap (SegalGamma.ofFun ![2, 1])) OrderHom.id

/-- The first of these points. -/
theorem cupPoints_first (hcb : c ≠ b) :
    (cupPoints hcb).pull (labelMap pr₀) OrderHom.id = singlePoint false b := by
  rw [cupPoints, capPoints, Family.pull_pull]
  exact Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)

/-- The second of these points. -/
theorem cupPoints_second (hcb : c ≠ b) :
    (cupPoints hcb).pull (labelMap pr₁) OrderHom.id = singlePoint true c := by
  rw [cupPoints, capPoints, Family.pull_pull]
  exact Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)

/-- Their fold is the end of the cup. -/
theorem cupPoints_fold (hcb : c ≠ b) :
    (cupPoints hcb).pull (labelMap gammaFold) OrderHom.id =
      (cupFamily hcb.symm).pull some (faceLevels 0 0) := by
  classical
  rw [cupPoints, capPoints, cupFamily, Family.pull_pull]
  refine Family.ext (funext (Fin.forall_fin_one.2 ?_))
  rw [Family.lists_pull_ofVec, Family.lists_pull_ofVec]
  show ([[upAt 0 c], [downAt 0 b]] : List _).toFinset =
    [[downAt 0 b], [upAt 0 c]].toFinset
  exact Finset.ext fun l ↦ by simp [or_comm]

/-- A cup prolonged by straight components. -/
def cupStrands (hab : a ≠ b) (hcb : c ≠ b) : Family 1 2 :=
  Family.ofVec ![[downAt 2 b, downAt 1 b, upAt 1 a, upAt 2 c]]
    (Fin.forall_fin_one.2 ⟨⟨3, 3, by decide, by decide, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩)
    (by simp [site, hab.symm, hcb.symm])

/-- The two straight components. -/
def strandPair (hab : a ≠ b) (hcb : c ≠ b) : Family 2 1 :=
  Family.ofVec ![[downAt 1 b, downAt 0 b], [upAt 0 a, upAt 1 c]]
    (Fin.forall_fin_two.2
      ⟨⟨⟨2, 0, by decide, by decide, rfl, rfl, rfl⟩, rfl⟩,
        ⟨⟨0, 2, by decide, by decide, rfl, rfl, rfl⟩, rfl⟩⟩)
    (by simp [site, hab.symm, hcb.symm])

/-- A zigzag read through two bracketings of three objects. -/
private theorem zigzag_eq_of_bracketings {D : Type*} [Category D] [MonoidalCategory D]
    {X Y Z U V W u : D} (υ : 𝟙_ D ≅ u) (q : Y ⊗ Z ≅ U) (r : X ⊗ Y ≅ V) (L : X ⊗ U ≅ W)
    (F : V ⊗ Z ≅ W) (assoc : (α_ X Y Z).hom ≫ X ◁ q.hom ≫ L.hom = r.hom ▷ Z ≫ F.hom)
    {S : X ⊗ u ≅ X} {S' : u ⊗ Z ≅ Z} {c : u ⟶ U} {k : V ⟶ u} {C₁ : X ⟶ W} {C₂ : W ⟶ Z}
    (lower : X ◁ c ≫ L.hom = S.hom ≫ C₁) (upper : k ▷ Z ≫ S'.hom = F.hom ≫ C₂)
    (left : υ.hom ▷ Z ≫ S'.hom = (λ_ Z).hom) (right : X ◁ υ.hom ≫ S.hom = (ρ_ X).hom) :
    X ◁ (υ.hom ≫ c ≫ q.inv) ≫ (α_ X Y Z).inv ≫ (r.hom ≫ k ≫ υ.inv) ▷ Z =
      (ρ_ X).hom ≫ (C₁ ≫ C₂) ≫ (λ_ Z).inv := by
  have hm : X ◁ q.inv ≫ (α_ X Y Z).inv ≫ r.hom ▷ Z = L.hom ≫ F.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, Category.assoc, ← assoc]
    simp
  rw [← Iso.inv_comp_eq] at upper
  rw [← cancel_mono (λ_ Z).hom, ← right]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hm, ← left]
  simp only [inv_hom_whiskerRight_assoc, reassoc_of% lower]
  rw [upper]

variable {G : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}
  [MonoidalCategory (hoCat (G.obj (1 : ℕ)))] [SymmetricCategory (hoCat (G.obj (1 : ℕ)))]
  (z : listsGamma ⟶ G) (h : InducedComparisons G)

omit [MonoidalCategory (hoCat (G.obj (1 : ℕ)))] [SymmetricCategory (hoCat (G.obj (1 : ℕ)))] in
/-- **Degenerate families give identities.** -/
theorem arrowClass_degenerate {m : ℕ} {F : Family m 1} (x : Family m 0)
    (hF : x.pull some degLevels = F) (hx : F.pull some (faceLevels 0 1) = x)
    (hy : F.pull some (faceLevels 0 0) = x) : arrowClass z F hx hy = 𝟙 (pointClass z x) := by
  subst hF
  have e := zeroSlice_map_familyCell z (SimplexCategory.σ (0 : Fin 1)) x
  rw [arrowClass, hoCat.homOfEdge_congr _ e.symm _ _ (e.symm ▸ edgeSource_familyCell z hx)
    (e.symm ▸ edgeTarget_familyCell z hy)]
  exact hoCat.homOfEdge_σ (G.obj m) (familyObj z x) (familyCell z x) _ _

omit [MonoidalCategory (hoCat (G.obj (1 : ℕ)))] [SymmetricCategory (hoCat (G.obj (1 : ℕ)))] in
/-- A straight component with one name is an identity. -/
theorem arrowClass_singleStrand_self (s : Bool) (a : Name) :
    arrowClass z (singleStrand s a a) (singleStrand_faces s a a).1 (singleStrand_faces s a a).2 =
      𝟙 (pointClass z (singlePoint s a)) :=
  arrowClass_degenerate z (singlePoint s a) (singlePoint_pull_degLevels s) _ _

/-- The value of the cup, as an arrow into the tensor product of its ends. -/
def cupPairing (hcb : c ≠ b) :
    𝟙_ (hoCat (G.obj (1 : ℕ))) ⟶
      pointClass z (singlePoint false b) ⊗ pointClass z (singlePoint true c) :=
  (emptyClassIso z h).hom ≫ arrowClass z (cupFamily hcb.symm) (cup_face_one hcb.symm) rfl ≫
    (pairClassIso z h (cupPoints hcb) (cupPoints_first hcb) (cupPoints_second hcb)
      (cupPoints_fold hcb)).inv

-- `smartUnfolding` is off where images of explicit lists are compared by `rfl`, which is slow
-- otherwise.
set_option smartUnfolding false in
/-- A straight component after the cup gives the cup of the other name. -/
theorem cupPairing_comp_strand (hab : a ≠ b) (hcb : c ≠ b) :
    cupPairing z h hab ≫ pointClass z (singlePoint false b) ◁
        arrowClass z (singleStrand true a c) (singleStrand_faces true a c).1
          (singleStrand_faces true a c).2 = cupPairing z h hcb := by
  have hA : (strandPair hab hcb).pull (labelMap pr₀) OrderHom.id = singleStrand false b b :=
    Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)
  have hB : (strandPair hab hcb).pull (labelMap pr₁) OrderHom.id = singleStrand true a c :=
    Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)
  have hP : (strandPair hab hcb).pull some (faceLevels 0 1) = cupPoints hab := by
    rw [strandPair, cupPoints, capPoints]
    exact Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have hP' : (strandPair hab hcb).pull some (faceLevels 0 0) = cupPoints hcb := by
    rw [strandPair, cupPoints, capPoints]
    exact Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have h₂ : (cupStrands hab hcb).pull some (faceLevels 1 2) = cupFamily hab.symm :=
    Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)
  have h₀ : (cupStrands hab hcb).pull some (faceLevels 1 0) =
      (strandPair hab hcb).pull (labelMap gammaFold) OrderHom.id :=
    Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 rfl)
  have h₁ : (cupStrands hab hcb).pull some (faceLevels 1 1) = cupFamily hcb.symm :=
    Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)
  have hC : ((strandPair hab hcb).pull (labelMap gammaFold) OrderHom.id).pull some
      (faceLevels 0 1) = (cupFamily hab.symm).pull some (faceLevels 0 0) := by
    rw [← h₀, ← h₂, Family.pull_pull, Family.pull_pull]
    exact congrArg (Family.pull _ · _) (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; rfl))
  have hC' : ((strandPair hab hcb).pull (labelMap gammaFold) OrderHom.id).pull some
      (faceLevels 0 0) = (cupFamily hcb.symm).pull some (faceLevels 0 0) := by
    rw [← h₀, ← h₁, Family.pull_pull, Family.pull_pull]
    exact congrArg (Family.pull _ · _) (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; rfl))
  have key := pairClassIso_naturality z h _ hA hB rfl hP hP' (singleStrand_faces false b b).1
    (singleStrand_faces true a c).1 hC (singleStrand_faces false b b).2
    (singleStrand_faces true a c).2 hC' (cupPoints_first hab) (cupPoints_second hab)
    (cupPoints_fold hab) (cupPoints_first hcb) (cupPoints_second hcb) (cupPoints_fold hcb)
  rw [arrowClass_singleStrand_self, id_tensorHom] at key
  rw [cupPairing, cupPairing, ← arrowClass_comp z (cupStrands hab hcb) h₂ h₀ h₁
    (cup_face_one hab.symm) rfl hC hC' (cup_face_one hcb.symm) rfl]
  simp only [Category.assoc]
  rw [← Iso.eq_comp_inv, Category.assoc] at key
  rw [key, Iso.inv_hom_id_assoc]

/-- The pairing of the cap, read through the comparison of its two points. -/
theorem capPairing_eq (hab : a ≠ b) {w : Family 1 0}
    (hw : (capFamily hab).pull some (faceLevels 0 1) = w) :
    capPairing z h hab (emptyClassIso z h) =
      (pairClassIso z h (capPoints hab) capPoints_first capPoints_second
        ((capFamily_face_one (hab := hab)).symm.trans hw)).hom ≫
        arrowClass z (capFamily hab) hw capFamily_face_zero ≫ (emptyClassIso z h).inv := by
  obtain rfl := capFamily_face_one.symm.trans hw
  simp [capPairing, pairClassIso]

set_option smartUnfolding false in
/-- **The zigzag of the cup with the cap is the straight component.** -/
theorem zigzag_cupPairing_capPairing (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pointClass z (singlePoint true a) ◁ cupPairing z h hbc.symm ≫ (α_ _ _ _).inv ≫
        capPairing z h hab (emptyClassIso z h) ▷ pointClass z (singlePoint true c) =
      (ρ_ _).hom ≫ arrowClass z (singleStrand true a c) (singleStrand_faces true a c).1
        (singleStrand_faces true a c).2 ≫ (λ_ _).inv := by
  let T := upPoints hab hac hbc
  let L := T.pull (labelMap Labels.last) OrderHom.id
  let F := T.pull (labelMap Labels.first) OrderHom.id
  let S := (upLower hab hac hbc).pull some (faceLevels 0 1)
  let S' := (upUpper hab hac hbc).pull some (faceLevels 0 0)
  let lo := (upLower hab hac hbc).pull (labelMap gammaFold) OrderHom.id
  let hi := (upUpper hab hac hbc).pull (labelMap gammaFold) OrderHom.id
  let w := T.pull (labelMap total) OrderHom.id
  have hT : ∀ {j : ℕ} {φ : Fin 3 → Option (Fin 2)} {ψ : Fin 2 → Option (Fin j)}
      {η : Fin 3 → Option (Fin j)} (_ : ∀ i, (φ i).bind ψ = η i),
      (T.pull φ OrderHom.id).pull ψ OrderHom.id = T.pull η OrderHom.id := fun e ↦ by
    rw [Family.pull_pull, funext e]
    rfl
  have t₀ : T.pull (labelMap (SegalGamma.segalMorphism 3 0)) OrderHom.id = singlePoint true a :=
    Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)
  have t₁ : T.pull (labelMap (SegalGamma.segalMorphism 3 1)) OrderHom.id = singlePoint false b :=
    Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)
  have t₁₂ : T.pull (labelMap (SegalGamma.ofFun ![0, 1, 2])) OrderHom.id = cupPoints hbc.symm := by
    rw [cupPoints, capPoints]
    exact Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have tu : T.pull (labelMap lastPair) OrderHom.id =
      (cupFamily hbc).pull some (faceLevels 0 0) :=
    Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 rfl)
  have tv : T.pull (labelMap firstPair) OrderHom.id =
      (capPoints hab).pull (labelMap gammaFold) OrderHom.id :=
    Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 rfl)
  have l₀ : L.pull (labelMap pr₀) OrderHom.id = singlePoint true a :=
    (hT (by decide)).trans t₀
  have l₁ : L.pull (labelMap pr₁) OrderHom.id = (cupFamily hbc).pull some (faceLevels 0 0) :=
    (hT (by decide)).trans tu
  have lw : L.pull (labelMap gammaFold) OrderHom.id = w := hT (by decide)
  have f₀ : F.pull (labelMap pr₀) OrderHom.id =
      (capPoints hab).pull (labelMap gammaFold) OrderHom.id := (hT (by decide)).trans tv
  have f₁ : F.pull (labelMap pr₁) OrderHom.id = singlePoint true c :=
    (hT (by decide)).trans upPoints_last
  have fw : F.pull (labelMap gammaFold) OrderHom.id = w := hT (by decide)
  have assoc := pairClassIso_associator z h T upPoints_pair t₁₂ rfl rfl t₀ t₁ upPoints_last tu tv
    rfl (cupPoints_first _) (cupPoints_second _) (cupPoints_fold _) capPoints_first
    capPoints_second rfl l₀ l₁ lw f₀ f₁ fw
  -- the two ends beside a family without components
  have s₀ : S.pull (labelMap pr₀) OrderHom.id = singlePoint true a :=
    (Family.pull_pull ..).trans (Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
  have s₂ : S.pull (labelMap gammaFold) OrderHom.id = singlePoint true a :=
    (Family.pull_pull ..).trans (Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
  have u₀ : S'.pull (labelMap pr₀) OrderHom.id = Family.empty 1 0 :=
    (Family.pull_pull ..).trans (Family.pull_ofVec_eq_empty (Fin.forall_fin_one.2 rfl))
  have u₁ : S'.pull (labelMap pr₁) OrderHom.id = singlePoint true c :=
    (Family.pull_pull ..).trans (Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
  have u₂ : S'.pull (labelMap gammaFold) OrderHom.id = singlePoint true c :=
    (Family.pull_pull ..).trans (Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
  have uS : (singlePoint true c).pull (labelMap (SegalGamma.ofFun ![2])) OrderHom.id = S' :=
    Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  let Sσ : Family 2 0 := (singlePoint true a).pull (labelMap (SegalGamma.ofFun ![2])) OrderHom.id
  have sσ : S.pull (labelMap (SegalGamma.ofFun ![2, 1])) OrderHom.id = Sσ :=
    (Family.pull_pull ..).trans (Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have σ₀ : Sσ.pull (labelMap pr₀) OrderHom.id = Family.empty 1 0 :=
    (Family.pull_pull ..).trans (Family.pull_ofVec_eq_empty (Fin.forall_fin_one.2 rfl))
  have σ₁ : Sσ.pull (labelMap pr₁) OrderHom.id = singlePoint true a :=
    (Family.pull_pull ..).trans (Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
  have σ₂ : Sσ.pull (labelMap gammaFold) OrderHom.id = singlePoint true a :=
    (Family.pull_pull ..).trans (Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl))
  have left := pairClassIso_leftUnitor z h uS u₀ u₁ u₂
  have right := pairClassIso_rightUnitor z h rfl sσ s₀ upLower_source_second s₂ σ₀ σ₁ σ₂
  -- the two halves
  have hswap : ∀ (X : Family 2 1) (i : Fin 2),
      (X.pull (labelMap gammaFold) OrderHom.id).pull some (faceLevels 0 i) =
        (X.pull some (faceLevels 0 i)).pull (labelMap gammaFold) OrderHom.id := fun X i ↦ by
    rw [Family.pull_pull, Family.pull_pull]
    refine congrArg (X.pull · _) (funext fun j ↦ ?_)
    simp
  have loB : (upLower hab hac hbc).pull (labelMap pr₁) OrderHom.id = cupFamily hbc :=
    Family.pull_ofVec_eq (Fin.forall_fin_one.2 rfl)
  have hlo : lo.pull some (faceLevels 0 1) = singlePoint true a := (hswap _ 1).trans s₂
  have hlo' : lo.pull some (faceLevels 0 0) = w := by
    rw [show lo = _ from rfl, hswap, upLower_target]
    exact lw
  have hhi : hi.pull some (faceLevels 0 1) = w := by
    rw [show hi = _ from rfl, hswap, upUpper_source]
    exact fw
  have hhi' : hi.pull some (faceLevels 0 0) = singlePoint true c := (hswap _ 0).trans u₂
  have lower := pairClassIso_naturality z h _ upLower_first loB rfl rfl upLower_target
    (singleStrand_faces true a a).1 (cup_face_one hbc) hlo (singleStrand_faces true a a).2 rfl
    hlo' s₀ upLower_source_second s₂ l₀ l₁ lw
  have upper := pairClassIso_naturality z h _ upUpper_first upUpper_second rfl upUpper_source rfl
    capFamily_face_one (singleStrand_faces true c c).1 hhi capFamily_face_zero
    (singleStrand_faces true c c).2 hhi' f₀ f₁ fw u₀ u₁ u₂
  rw [arrowClass_singleStrand_self, id_tensorHom] at lower
  rw [arrowClass_singleStrand_self, tensorHom_id] at upper
  have comp := arrowClass_comp z (upSnake hab hac hbc) upSnake_face_two upSnake_face_zero
    upSnake_face_one hlo hlo' hhi hhi' (singleStrand_faces true a c).1
    (singleStrand_faces true a c).2
  rw [← comp, capPairing_eq z h hab capFamily_face_one]
  exact zigzag_eq_of_bracketings _ _ _ _ _ assoc lower upper left right

/-- Two names have a third. -/
private theorem exists_third (a b : Name) : ∃ c : Name, a ≠ c ∧ b ≠ c := by
  obtain ⟨r, hr⟩ := (Set.toFinite {a 0, b 0}).exists_notMem
  exact ⟨fun _ ↦ r, fun e ↦ hr (Or.inl (congrFun e 0).symm),
    fun e ↦ hr (Or.inr (congrFun e 0).symm)⟩

/-- **The cup and the cap are duality data**: some exact pairing of the two points has the cup as
coevaluation and the cap as evaluation. -/
theorem exists_exactPairing_cupPairing (hab : a ≠ b) :
    ∃ p : ExactPairing (pointClass z (singlePoint false b)) (pointClass z (singlePoint true a)),
      p.coevaluation' = cupPairing z h hab ∧
        p.evaluation' = capPairing z h hab (emptyClassIso z h) := by
  obtain ⟨c, hac, hbc⟩ := exists_third a b
  have hG := h.isSymmetricMonoidal
  obtain ⟨p, hp⟩ := exists_exactPairing_capPairing z hG h hab hac hbc (emptyClassIso z h)
  refine ⟨p, ?_, hp⟩
  let k := arrowClass z (singleStrand true a c) (singleStrand_faces true a c).1
    (singleStrand_faces true a c).2
  have : IsIso k := isIso_arrowClass_singleStrand z hG true c rfl _ _
  let _ : ExactPairing (pointClass z (singlePoint false b)) (pointClass z (singlePoint true a)) := p
  have e : η_ (pointClass z (singlePoint false b)) (pointClass z (singlePoint true a)) ≫
      pointClass z (singlePoint false b) ◁ k = cupPairing z h hbc.symm := by
    refine (tensorLeftHomEquiv _ _ (pointClass z (singlePoint true a)) _).symm.injective ?_
    rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft]
    have key := zigzag_cupPairing_capPairing z h hab hac hbc
    rw [← hp] at key
    change _ = _ ◁ cupPairing z h hbc.symm ≫ (α_ _ _ _).inv ≫ p.evaluation' ▷ _ ≫ (λ_ _).hom
    rw [reassoc_of% key]
    simp [k]
  rw [← cupPairing_comp_strand z h hab hbc.symm, cancel_mono] at e
  exact e

omit [SymmetricCategory (hoCat (G.obj (1 : ℕ)))] in
/-- An endomorphism of the unit acts on both sides of an object in the same way. -/
private theorem unit_scalar {W : hoCat (G.obj (1 : ℕ))} (s : 𝟙_ _ ⟶ 𝟙_ (hoCat (G.obj (1 : ℕ)))) :
    (∀ c : 𝟙_ _ ⟶ W, c ≫ (λ_ W).inv ≫ s ▷ W ≫ (λ_ W).hom = s ≫ c) ∧
      ∀ d : W ⟶ 𝟙_ _, ((λ_ W).inv ≫ s ▷ W ≫ (λ_ W).hom) ≫ d = d ≫ s := by
  refine ⟨fun c ↦ ?_, fun d ↦ ?_⟩
  · rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality]
    simp [unitors_equal, unitors_inv_equal]
  · simp only [Category.assoc]
    rw [← leftUnitor_naturality, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
    simp [unitors_equal, unitors_inv_equal]

include h in
/-- **The cup and the cap against any exact pairing at the point**: for an exact pairing at an
object isomorphic to the positive point one isomorphism of the middle takes the cup to the
coevaluation and the cap to the braiding followed by the evaluation. -/
theorem exists_middle_iso (hab : a ≠ b) {w : Family 1 0}
    (hw : (cupFamily hab.symm).pull some (faceLevels 0 0) = w)
    (hw' : (capFamily hab).pull some (faceLevels 0 1) = w) {X Y : hoCat (G.obj (1 : ℕ))}
    (p : ExactPairing X Y) (e : pointClass z (singlePoint true a) ≅ X)
    (υ : 𝟙_ (hoCat (G.obj (1 : ℕ))) ≅ pointClass z (Family.empty 1 0)) :
    ∃ θ : pointClass z w ≅ X ⊗ Y,
      arrowClass z (cupFamily hab.symm) (cup_face_one hab.symm) hw ≫ θ.hom =
          υ.inv ≫ p.coevaluation' ∧
        arrowClass z (capFamily hab) hw' capFamily_face_zero =
          θ.hom ≫ (β_ X Y).hom ≫ p.evaluation' ≫ υ.hom := by
  subst hw
  obtain ⟨q, hq, hq'⟩ := exists_exactPairing_cupPairing z h hab
  let _ : ExactPairing (pointClass z (singlePoint false b)) (pointClass z (singlePoint true a)) := q
  let q' := BraidedCategory.exactPairing_swap (pointClass z (singlePoint false b))
    (pointClass z (singlePoint true a))
  obtain ⟨f, hf, hf'⟩ := exists_iso_of_exactPairing p q' e.symm
  let υ₀ := emptyClassIso z h
  let Q := pairClassIso z h (cupPoints hab) (cupPoints_first hab) (cupPoints_second hab)
    (cupPoints_fold hab)
  let s : 𝟙_ (hoCat (G.obj (1 : ℕ))) ≅ 𝟙_ _ := υ₀ ≪≫ υ.symm
  let θ₀ := Q.symm ≪≫ (β_ _ _).symm ≪≫ (e ⊗ᵢ f)
  refine ⟨θ₀ ≪≫ ((λ_ (X ⊗ Y)).symm ≪≫ whiskerRightIso s (X ⊗ Y) ≪≫ λ_ (X ⊗ Y)), ?_, ?_⟩
  · have h₀ : arrowClass z (cupFamily hab.symm) (cup_face_one hab.symm) rfl ≫ θ₀.hom =
        υ₀.inv ≫ p.coevaluation' := by
      rw [← hf]
      change _ = υ₀.inv ≫ (q.coevaluation' ≫ (β_ _ _).inv) ≫ _
      rw [hq]
      simp [θ₀, Q, υ₀, cupPairing]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
    rw [reassoc_of% h₀, (unit_scalar s.hom).1]
    simp [s]
  · have h₀ : θ₀.hom ≫ (β_ X Y).hom ≫ p.evaluation' ≫ υ₀.hom =
        arrowClass z (capFamily hab) hw' capFamily_face_zero := by
      have hev : (f.hom ⊗ₘ e.hom) ≫ p.evaluation' = (β_ _ _).hom ≫ q.evaluation' := hf'
      simp only [θ₀, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Category.assoc,
        BraidedCategory.braiding_naturality_assoc, Iso.inv_hom_id_assoc, reassoc_of% hev]
      rw [hq', capPairing_eq z h hab hw']
      have hβ := pairClassIso_braiding z h
        (show (cupPoints hab).pull (labelMap (SegalGamma.ofFun ![2, 1])) OrderHom.id =
            capPoints hab by
          rw [cupPoints, capPoints, Family.pull_pull]
          exact Family.pull_ofVec_eq (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
        (cupPoints_first hab) (cupPoints_second hab) (cupPoints_fold hab) capPoints_first
        capPoints_second ((capFamily_face_one (hab := hab)).symm.trans hw')
      simp only [υ₀, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [reassoc_of% hβ, Iso.inv_hom_id_assoc]
    rw [← h₀]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
    have key := (unit_scalar s.hom).2 ((β_ X Y).hom ≫ p.evaluation')
    simp only [Category.assoc] at key
    rw [reassoc_of% key]
    simp [s]

end FusionFieldTheory.Boundary

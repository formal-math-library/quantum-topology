/-
The standard paths of associativity and units of planes, read as the associator and the unitors.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesCells

/-!
# Associativity and units on planes

Read at the standard embeddings of planes, the straight path between the two iterated
multiplications is the associator, and the straight paths from the identity to the units on the
left and on the right are the inverse unitors: the motions of round discs are homotopic to these
paths between the comparisons of the halves with the half-planes.

## Main results

* `FactorizationHomology.Bridge.HalfPlane.ValComparison.assoc_planes`
* `ValComparison.unit_left_planes`, `ValComparison.unit_right_planes`
-/

universe w v u u₀

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

/-- From the halves to the half-planes, the first two of three multiplied first. -/
def assocStartPath :
    Path ((configHom.{u₀} (s := 3) (r := 2)) (Canon.DiscConfiguration.pair 1) ≫
        (configHom (s := 2) (r := 1)) (Canon.DiscConfiguration.pair 0))
      (mulLeftMap.toHom ≫ mulMap.toHom) :=
  (tamePath isTame_assocStart).cast
    (by
      rw [assocStart, besideEmbedding_pairFamily_zero, pairFamily_zero, PlanesEmbedding.toHom_comp]
      rfl)
    (by rw [assocStart, pairFamily_one, besideEmbedding_one_mulMap, PlanesEmbedding.toHom_comp])

/-- From the halves to the half-planes, the last two of three multiplied first. -/
def assocEndPath :
    Path (((configHom.{u₀} (s := 3) (r := 3))
          (Canon.DiscConfiguration.relabel (Canon.rotateThree 0)) ≫
        (configHom (s := 3) (r := 2)) (Canon.DiscConfiguration.pair 1) ≫
          (configHom (s := 2) (r := 2)) (Canon.DiscConfiguration.relabel (Canon.swapFirst 0))) ≫
        (configHom (s := 2) (r := 1)) (Canon.DiscConfiguration.pair 0))
      (mulRightMap.toHom ≫ mulMap.toHom) :=
  (tamePath isTame_assocEnd).cast
    (by
      rw [assocEnd, besideRight, besideEmbedding_pairFamily_zero, pairFamily_zero,
        PlanesEmbedding.toHom_comp, PlanesEmbedding.toHom_comp, PlanesEmbedding.toHom_comp]
      rfl)
    (by rw [assocEnd, pairFamily_one, besideRight_mulMap, PlanesEmbedding.toHom_comp])

/-- The motion of associativity, on planes. -/
def assocMotionPath :
    Path ((configHom.{u₀} (s := 3) (r := 2)) (Canon.DiscConfiguration.pair 1) ≫
        (configHom (s := 2) (r := 1)) (Canon.DiscConfiguration.pair 0))
      (((configHom (s := 3) (r := 3)) (Canon.DiscConfiguration.relabel (Canon.rotateThree 0)) ≫
        (configHom (s := 3) (r := 2)) (Canon.DiscConfiguration.pair 1) ≫
          (configHom (s := 2) (r := 2)) (Canon.DiscConfiguration.relabel (Canon.swapFirst 0))) ≫
        (configHom (s := 2) (r := 1)) (Canon.DiscConfiguration.pair 0)) :=
  (tamePath isTame_assocMotion).cast
    (assocStartPath.{u₀}.source.symm.trans
      (congrArg PlanesEmbedding.toHom assocMotion_zero.symm))
    (assocEndPath.{u₀}.source.symm.trans
      (congrArg PlanesEmbedding.toHom assocMotion_one.symm))

/-- From the halves to the half-planes, the unit on the left. -/
def unitLeftStartPath :
    Path (unitLeftMap.toHom ≫ (configHom.{u₀} (s := 2) (r := 1)) (Canon.DiscConfiguration.pair 0))
      (unitLeftMap.toHom ≫ mulMap.toHom) :=
  (tamePath isTame_unitLeftStart).cast
    (by rw [unitLeftStart, pairFamily_zero, spreadConfig_drop_one, PlanesEmbedding.toHom_comp]; rfl)
    (by rw [unitLeftStart, pairFamily_one, spreadConfig_drop_one, PlanesEmbedding.toHom_comp])

/-- From the halves to the half-planes, the unit on the right. -/
def unitRightStartPath :
    Path (unitRightMap.toHom ≫ (configHom.{u₀} (s := 2) (r := 1)) (Canon.DiscConfiguration.pair 0))
      (unitRightMap.toHom ≫ mulMap.toHom) :=
  (tamePath isTame_unitRightStart).cast
    (by
      rw [unitRightStart, pairFamily_zero, ← comp_assoc, drop_one_comp_swap,
        PlanesEmbedding.toHom_comp]
      rfl)
    (by rw [unitRightStart, pairFamily_one, ← comp_assoc, drop_one_comp_swap,
      PlanesEmbedding.toHom_comp])

/-- The growing of the right half disc, on planes. -/
def growRightPath :
    Path (unitLeftMap.toHom ≫ (configHom.{u₀} (s := 2) (r := 1)) (Canon.DiscConfiguration.pair 0))
      (𝟙 (planes.{u₀} 1)) :=
  (tamePath (isTame_growMotion 1 norm_one)).cast
    (unitLeftStartPath.{u₀}.source.symm.trans (congrArg PlanesEmbedding.toHom
      (by rw [growMotion, config_grow_one_zero, spreadConfig_compConfig, unitLeftStart,
        pairFamily_zero])))
    ((PlanesEmbedding.toHom_refl 1).symm.trans
      (congrArg PlanesEmbedding.toHom (growMotion_one _ _).symm))

/-- The growing of the left half disc, on planes. -/
def growLeftPath :
    Path (unitRightMap.toHom ≫ (configHom.{u₀} (s := 2) (r := 1)) (Canon.DiscConfiguration.pair 0))
      (𝟙 (planes.{u₀} 1)) :=
  (tamePath (isTame_growMotion (-1) (by simp))).cast
    (unitRightStartPath.{u₀}.source.symm.trans (congrArg PlanesEmbedding.toHom
      (by rw [growMotion, config_grow_neg_one_zero]
          simp only [spreadConfig_compConfig, unitRightStart, pairFamily_zero])))
    ((PlanesEmbedding.toHom_refl 1).symm.trans
      (congrArg PlanesEmbedding.toHom (growMotion_one _ _).symm))

end FactorizationHomology.Bridge

namespace FactorizationHomology.Bridge.HalfPlane

open Disk2Op

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {σ : DiscCocone k A A orientation} {ψ : σ.oneDisc whole ≅ 𝟭 A} {l m n : ℕ}

/-- Moving along an isotopy and back is no move. -/
theorem moveRead_symm {f g : Mor m n} (γ : Path f g) {L : (Fin m → A) ⥤ (Fin n → A)}
    (a : (Val σ m n).obj ⟨g⟩ ≅ L) : moveRead γ.symm (moveRead γ a) = a := by
  rw [moveRead_trans, moveRead_congr (δ := Path.refl g), moveRead_refl]
  rw [pathClass_trans, pathClass_symm, pathClass_refl]
  exact Groupoid.inv_comp _

/-- A square of isotopies of planes, on readings. -/
theorem moveRead_square {a b b' c : planes.{u₀} m ⟶ planes.{u₀} n} {p : Path a b}
    {q : Path b c} {p' : Path a b'} {q' : Path b' c}
    (h : pathClass p ≫ pathClass q = pathClass p' ≫ pathClass q')
    {L : (Fin m → A) ⥤ (Fin n → A)} (R : (Val σ m n).obj ⟨planesMor b⟩ ≅ L) :
    moveRead (planesPath q') (moveRead (planesPath q).symm R) =
      moveRead (planesPath p').symm (moveRead (planesPath p) R) := by
  rw [moveRead_trans, moveRead_trans]
  refine moveRead_congr ?_ R
  have h' := pathClass_planesPath_comp h
  rw [pathClass_trans, pathClass_trans] at h'
  rw [pathClass_trans, pathClass_trans, pathClass_symm, pathClass_symm,
    ← cancel_epi (pathClass (planesPath p')), ← Category.assoc, ← h', Category.assoc,
    Groupoid.comp_inv, Category.comp_id, ← Category.assoc, Groupoid.comp_inv, Category.id_comp]

/-- An equation at the whole disc passes moves and casts. -/
theorem app_move_cast {f g g' h : Mor m 1} (P : Path f g) (e : g = g')
    {L L' : (Fin m → A) ⥤ (Fin 1 → A)} (R : (Val σ m 1).obj ⟨g'⟩ ≅ L) (Q : Path g' h)
    (R' : (Val σ m 1).obj ⟨h⟩ ≅ L') (x : Fin m → A) (φ : L.obj x 0 ⟶ L'.obj x 0)
    (hR : ((Val σ m 1).map (X := ⟨g'⟩) (Y := ⟨h⟩) (Path.Homotopic.Quotient.mk Q)).app x 0 ≫
      R'.hom.app x 0 = R.hom.app x 0 ≫ φ) :
    (moveRead P (castRead e (moveRead Q R'))).hom.app x 0 =
      (moveRead P (castRead e R)).hom.app x 0 ≫ φ := by
  subst e
  rw [castRead_rfl, castRead_rfl]
  show _ ≫ _ = (_ ≫ _) ≫ φ
  rw [Category.assoc]
  exact congrArg (_ ≫ ·) hR

/-- An equation at the whole disc, backwards and through a cast. -/
theorem app_symm_cast {f g g₀ : Mor m 1} (e : g₀ = g) (P : Path f g)
    {L L' : (Fin m → A) ⥤ (Fin 1 → A)} (R : (Val σ m 1).obj ⟨f⟩ ≅ L)
    (R' : (Val σ m 1).obj ⟨g⟩ ≅ L') (x : Fin m → A) (φ : L.obj x 0 ≅ L'.obj x 0)
    (h : ((Val σ m 1).map (X := ⟨f⟩) (Y := ⟨g⟩) (Path.Homotopic.Quotient.mk P)).app x 0 ≫
      R'.hom.app x 0 = R.hom.app x 0 ≫ φ.hom) :
    (castRead e (moveRead P.symm R)).hom.app x 0 =
      (castRead e R').hom.app x 0 ≫ φ.inv := by
  subst e
  rw [castRead_rfl, castRead_rfl]
  have h₁ : R.hom.app x 0 = (moveRead P R').hom.app x 0 ≫ φ.inv := by
    show _ = (_ ≫ _) ≫ φ.inv
    rw [Category.assoc]
    exact (Iso.eq_comp_inv φ).2 h.symm |>.trans (Category.assoc _ _ _)
  show _ ≫ _ = _
  rw [h₁, ← Category.assoc]
  exact congrArg (fun r : (Val σ m 1).obj ⟨g₀⟩ ≅ L' => r.hom.app x 0 ≫ φ.inv) (moveRead_symm P R')

/-- An equation at the whole disc passes a square of isotopies of planes. -/
theorem app_square {a b b' c : planes.{u₀} m ⟶ planes.{u₀} 1} {p : Path a b} {q : Path b c}
    {p' : Path a b'} {q' : Path b' c}
    (h : pathClass p ≫ pathClass q = pathClass p' ≫ pathClass q') {g g' : Mor m 1}
    (eg : planesMor a = g) (eg' : planesMor b = g') (P : Path g g')
    (hP : ∀ t, planesMor (p t) = P t) {L L' : (Fin m → A) ⥤ (Fin 1 → A)}
    {R : (Val σ m 1).obj ⟨g⟩ ≅ L} {R' : (Val σ m 1).obj ⟨g'⟩ ≅ L'}
    {R₁ : (Val σ m 1).obj ⟨planesMor b'⟩ ≅ L} {R₂ : (Val σ m 1).obj ⟨planesMor c⟩ ≅ L'}
    (h₁ : R₁ = moveRead (planesPath p').symm (castRead eg R))
    (h₂ : R₂ = moveRead (planesPath q).symm (castRead eg' R'))
    (x : Fin m → A) (φ : L.obj x 0 ⟶ L'.obj x 0)
    (hR : ((Val σ m 1).map (X := ⟨g⟩) (Y := ⟨g'⟩) (Path.Homotopic.Quotient.mk P)).app x 0 ≫
      R'.hom.app x 0 = R.hom.app x 0 ≫ φ) :
    (moveRead (planesPath q') R₂).hom.app x 0 = R₁.hom.app x 0 ≫ φ := by
  rw [h₁, h₂, moveRead_square h, moveRead_castRead (planesPath p) P hP eg eg']
  exact app_move_cast _ _ R P R' x φ hR

/-- An equation at the whole disc passes a triangle of isotopies of planes. -/
theorem app_triangle {a b c : planes.{u₀} m ⟶ planes.{u₀} 1} {p : Path a c} {q : Path a b}
    {s : Path c b} (h : pathClass p ≫ pathClass s = pathClass q) {g g' : Mor m 1}
    (eg : planesMor a = g) (eg' : planesMor c = g') (P : Path g g')
    (hP : ∀ t, planesMor (p t) = P t) {L L' : (Fin m → A) ⥤ (Fin 1 → A)}
    {R : (Val σ m 1).obj ⟨g⟩ ≅ L} {R' : (Val σ m 1).obj ⟨g'⟩ ≅ L'}
    {R₁ : (Val σ m 1).obj ⟨planesMor b⟩ ≅ L}
    (h₁ : R₁ = moveRead (planesPath q).symm (castRead eg R))
    (x : Fin m → A) (φ : L.obj x 0 ≅ L'.obj x 0)
    (hR : ((Val σ m 1).map (X := ⟨g⟩) (Y := ⟨g'⟩) (Path.Homotopic.Quotient.mk P)).app x 0 ≫
      R'.hom.app x 0 = R.hom.app x 0 ≫ φ.hom) :
    (moveRead (planesPath s) R₁).hom.app x 0 = (castRead eg' R').hom.app x 0 ≫ φ.inv := by
  rw [h₁, moveRead_square (p := Path.refl _) (q := q) (p' := p) (q' := s)
    (by rw [pathClass_refl, Category.id_comp]; exact h.symm),
    show planesPath (Path.refl a) = Path.refl _ from Path.ext rfl, moveRead_refl,
    moveRead_castRead (planesPath p).symm P.symm (fun t => hP (unitInterval.symm t)) eg' eg]
  exact app_symm_cast _ P R R' x φ hR

variable (σ ψ) in
/-- The reading at a renumbering of planes is the cast one. -/
theorem relabelRead_eq_castRead {r : ℕ} (τ : Equiv.Perm (Fin r)) :
    relabelRead.{w, v, u, u₀} σ ψ τ =
      castRead ((planesMor_spreadConfig _).trans (ofConfig_relabel τ)) (relabelAtMor σ ψ τ) :=
  castRead_castRead (planesMor_spreadConfig _) (ofConfig_relabel τ) _

namespace ValComparison

variable (V : ValComparison σ ψ)

/-- Readings at composites of two, the first kept. -/
theorem planesComp_move_right {φ : planes.{u₀} l ⟶ planes.{u₀} m}
    {χ χ' : planes.{u₀} m ⟶ planes.{u₀} n} (δ : Path χ χ') (P : Path (φ ≫ χ) (φ ≫ χ'))
    (hP : ∀ t, P t = φ ≫ δ t) {L : (Fin l → A) ⥤ (Fin m → A)}
    {M : (Fin m → A) ⥤ (Fin n → A)} (a : (Val σ l m).obj ⟨planesMor φ⟩ ≅ L)
    (b : (Val σ m n).obj ⟨planesMor χ'⟩ ≅ M) :
    V.planesComp a (moveRead (planesPath δ) b) rfl =
      moveRead (planesPath P) (V.planesComp a b rfl) := by
  have h := V.planesComp_move (Path.refl φ) δ P hP rfl rfl a b
  rw [show planesPath (Path.refl φ) = Path.refl _ from Path.ext rfl, moveRead_refl] at h
  exact h.symm

theorem planesMor_assocLeft :
    planesMor ((configHom.{u₀} (s := 3) (r := 2)) (DiscConfiguration.pair 1) ≫
        (configHom (s := 2) (r := 1)) (DiscConfiguration.pair 0)) =
      assocLeftMor :=
  (planesMor_comp _ _).trans
    (congrArg₂ Mor.comp (planesMor_spreadConfig _) (planesMor_spreadConfig _))

theorem planesMor_assocRight :
    planesMor (((configHom.{u₀} (s := 3) (r := 3)) (DiscConfiguration.relabel (rotateThree 0)) ≫
      (configHom (s := 3) (r := 2)) (DiscConfiguration.pair 1) ≫
        (configHom (s := 2) (r := 2)) (DiscConfiguration.relabel (swapFirst 0))) ≫
      (configHom (s := 2) (r := 1)) (DiscConfiguration.pair 0)) = assocRightMor := by
  rw [planesMor_comp, planesMor_comp, planesMor_comp]
  show (planesMor (spreadConfig _).toHom |>.comp ((planesMor (spreadConfig _).toHom).comp
    (planesMor (spreadConfig _).toHom))).comp (planesMor (spreadConfig _).toHom) = _
  rw [planesMor_spreadConfig, planesMor_spreadConfig, planesMor_spreadConfig,
    planesMor_spreadConfig, ofConfig_relabel, ofConfig_relabel, Mor.comp_assoc, Mor.comp_assoc]

/-- Four generators in a row, the last three first. -/
theorem planesComp_three {m₁ m₂ m₃ : ℕ} {φ₁ : planes.{u₀} l ⟶ planes.{u₀} m₁}
    {φ₂ : planes.{u₀} m₁ ⟶ planes.{u₀} m₂} {φ₃ : planes.{u₀} m₂ ⟶ planes.{u₀} m₃}
    {χ : planes.{u₀} m₃ ⟶ planes.{u₀} n} {f₁ : Mor l m₁} {f₂ : Mor m₁ m₂} {f₃ : Mor m₂ m₃}
    {g : Mor m₃ n} (h₁ : planesMor φ₁ = f₁) (h₂ : planesMor φ₂ = f₂) (h₃ : planesMor φ₃ = f₃)
    (hg : planesMor χ = g) {L₁ : (Fin l → A) ⥤ (Fin m₁ → A)}
    {L₂ : (Fin m₁ → A) ⥤ (Fin m₂ → A)} {L₃ : (Fin m₂ → A) ⥤ (Fin m₃ → A)}
    {M : (Fin m₃ → A) ⥤ (Fin n → A)} {a' : (Val σ l m₁).obj ⟨planesMor φ₁⟩ ≅ L₁}
    {b' : (Val σ m₁ m₂).obj ⟨planesMor φ₂⟩ ≅ L₂} {c' : (Val σ m₂ m₃).obj ⟨planesMor φ₃⟩ ≅ L₃}
    {d' : (Val σ m₃ n).obj ⟨planesMor χ⟩ ≅ M} (a : (Val σ l m₁).obj ⟨f₁⟩ ≅ L₁)
    (b : (Val σ m₁ m₂).obj ⟨f₂⟩ ≅ L₂) (c : (Val σ m₂ m₃).obj ⟨f₃⟩ ≅ L₃)
    (d : (Val σ m₃ n).obj ⟨g⟩ ≅ M) (ha : a' = castRead h₁ a) (hb : b' = castRead h₂ b)
    (hc : c' = castRead h₃ c) (hd : d' = castRead hg d)
    (E : planesMor ((φ₁ ≫ φ₂ ≫ φ₃) ≫ χ) = f₁.comp (f₂.comp (f₃.comp g))) :
    V.planesComp (V.planesComp a' (V.planesComp b' c' rfl) rfl) d' rfl =
      castRead E (V.readComp a (V.readComp b (V.readComp c d))) := by
  subst ha hb hc hd
  rw [V.planesComp_castRead h₂ h₃, V.planesComp_castRead h₁, V.planesComp_castRead _ hg,
    V.readComp_readComp, V.readComp_readComp, V.readComp_castRead_right, castRead_castRead,
    castRead_castRead]

/-- Three generators in a row, the first two first. -/
theorem planesComp_two {m₁ m₂ : ℕ} {φ₁ : planes.{u₀} l ⟶ planes.{u₀} m₁}
    {φ₂ : planes.{u₀} m₁ ⟶ planes.{u₀} m₂} {θ : planes.{u₀} l ⟶ planes.{u₀} m₂}
    {χ : planes.{u₀} m₂ ⟶ planes.{u₀} n} {f₁ : Mor l m₁} {f₂ : Mor m₁ m₂} {g : Mor m₂ n}
    (h₁ : planesMor φ₁ = f₁) (h₂ : planesMor φ₂ = f₂) (hg : planesMor χ = g)
    {L₁ : (Fin l → A) ⥤ (Fin m₁ → A)} {L₂ : (Fin m₁ → A) ⥤ (Fin m₂ → A)}
    {M : (Fin m₂ → A) ⥤ (Fin n → A)} {a' : (Val σ l m₁).obj ⟨planesMor φ₁⟩ ≅ L₁}
    {b' : (Val σ m₁ m₂).obj ⟨planesMor φ₂⟩ ≅ L₂} {c' : (Val σ m₂ n).obj ⟨planesMor χ⟩ ≅ M}
    (a : (Val σ l m₁).obj ⟨f₁⟩ ≅ L₁) (b : (Val σ m₁ m₂).obj ⟨f₂⟩ ≅ L₂)
    (c : (Val σ m₂ n).obj ⟨g⟩ ≅ M) (ha : a' = castRead h₁ a) (hb : b' = castRead h₂ b)
    (hc : c' = castRead hg c) (e : φ₁ ≫ φ₂ = θ)
    (E : planesMor (θ ≫ χ) = f₁.comp (f₂.comp g)) :
    V.planesComp (V.planesComp a' b' e) c' rfl =
      castRead E (V.readComp a (V.readComp b c)) := by
  subst ha hb hc e
  rw [V.planesComp_castRead h₁ h₂, V.planesComp_castRead _ hg, V.readComp_readComp,
    castRead_castRead]

/-- Both multiplications from the left are the round ones, moved. -/
theorem planesComp_mulLeftRead :
    V.planesComp (mulLeftRead.{w, v, u, u₀} σ ψ) (mulRead σ ψ) rfl =
      moveRead (planesPath assocStartPath).symm (castRead planesMor_assocLeft V.readAssocLeft) := by
  refine (V.planesComp_move mulLeftBack pairBack assocStartPath.symm
    (fun t => (PlanesEmbedding.toHom_comp _ _).trans rfl) rfl rfl
    (configRead _ (mergeAt σ ψ 1)) (configRead _ (mergeAt σ ψ 0))).symm.trans ?_
  exact congrArg (moveRead _)
    (V.planesComp_castRead (planesMor_spreadConfig _) (planesMor_spreadConfig _) _ _ rfl)

/-- Both multiplications from the right are the round ones, moved. -/
theorem planesComp_mulRightRead :
    V.planesComp (V.mulRightRead.{w, v, u, u₀}) (mulRead σ ψ) rfl =
      moveRead (planesPath assocEndPath).symm
        (castRead planesMor_assocRight V.readAssocRight) := by
  refine (V.planesComp_move mulRightBack pairBack assocEndPath.symm
    (fun t => (PlanesEmbedding.toHom_comp _ _).trans rfl) rfl rfl _
    (configRead _ (mergeAt σ ψ 0))).symm.trans ?_
  exact congrArg (moveRead _) (V.planesComp_three _ (planesMor_spreadConfig _) _
    (planesMor_spreadConfig _) _ _ _ _ (relabelRead_eq_castRead σ ψ _) rfl
    (relabelRead_eq_castRead σ ψ _) rfl _)

/-- The straight path of associativity is the associator. -/
theorem assoc_planes (x : Fin 3 → A) :
    ((moveRead (planesPath (φ := CategoryStruct.comp (Y := planes 2) mulLeftMap.toHom mulMap.toHom)
          (φ' := CategoryStruct.comp (Y := planes 2) mulRightMap.toHom mulMap.toHom)
          planesAssocPath.{u₀})
        (V.planesComp V.mulRightRead (mulRead σ ψ) rfl)).hom.app x 0 : _ ⟶ _) =
      (V.planesComp (mulLeftRead σ ψ) (mulRead σ ψ) rfl).hom.app x 0 ≫
        (α_ (x 0) (x 1) (x 2)).hom ≫ eqToHom (assocRight_label x) :=
  app_square (b' := CategoryStruct.comp (Y := planes 2) mulLeftMap.toHom mulMap.toHom)
    (c := CategoryStruct.comp (Y := planes 2) mulRightMap.toHom mulMap.toHom)
    (pathClass_assocMotion assocMotionPath assocEndPath assocStartPath planesAssocPath
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    planesMor_assocLeft planesMor_assocRight
    ((planesPath assocMotionPath.{u₀}).cast planesMor_assocLeft.symm planesMor_assocRight.symm)
    (fun _ => rfl) V.planesComp_mulLeftRead V.planesComp_mulRightRead x _
    (V.assoc_top _ (fun t => planesMor_spreadConfig ((DiscMotion.assoc 0).config t)) x)

theorem planesMor_unitLeft :
    planesMor (unitLeftMap.toHom ≫
        (configHom.{u₀} (s := 2) (r := 1)) (DiscConfiguration.pair 0)) = unitLeftMor :=
  (planesMor_comp _ _).trans (congrArg₂ Mor.comp
    ((congrArg (fun f => planesMor (PlanesEmbedding.toHom f)) spreadConfig_drop_one.symm).trans
      (planesMor_spreadConfig _))
    (planesMor_spreadConfig _))

theorem planesMor_unitRight :
    planesMor (unitRightMap.toHom ≫
        (configHom.{u₀} (s := 2) (r := 1)) (DiscConfiguration.pair 0)) = unitRightMor := by
  rw [← drop_one_comp_swap, planesMor_comp, PlanesEmbedding.toHom_comp, planesMor_comp]
  show ((planesMor (spreadConfig _).toHom).comp (planesMor (spreadConfig _).toHom)).comp
    (planesMor (spreadConfig _).toHom) = _
  rw [planesMor_spreadConfig, planesMor_spreadConfig, planesMor_spreadConfig, ofConfig_relabel,
    Mor.comp_assoc]

/-- The unit on the left multiplied is the round one, moved. -/
theorem planesComp_unitLeftRead :
    V.planesComp (unitLeftRead.{w, v, u, u₀} σ ψ) (mulRead σ ψ) rfl =
      moveRead (planesPath unitLeftStartPath).symm
        (castRead planesMor_unitLeft V.readUnitLeft) := by
  refine (V.planesComp_move_right pairBack unitLeftStartPath.symm (fun t => ?_)
    (unitLeftRead σ ψ) (configRead _ (mergeAt σ ψ 0))).trans (congrArg (moveRead _) ?_)
  · refine (PlanesEmbedding.toHom_comp _ _).trans ?_
    rw [spreadConfig_drop_one]
    rfl
  · exact (congrArg (fun a => V.planesComp a (configRead _ (mergeAt σ ψ 0)) rfl)
      (castRead_castRead _ _ (dropAt σ ψ 1))).trans
      (V.planesComp_castRead _ (planesMor_spreadConfig _) _ _ rfl)

/-- The unit on the right multiplied is the round one, moved. -/
theorem planesComp_unitRightRead :
    V.planesComp (V.unitRightRead.{w, v, u, u₀}) (mulRead σ ψ) rfl =
      moveRead (planesPath unitRightStartPath).symm
        (castRead planesMor_unitRight V.readUnitRight) := by
  refine (V.planesComp_move_right pairBack unitRightStartPath.symm (fun t => ?_)
    V.unitRightRead (configRead _ (mergeAt σ ψ 0))).trans (congrArg (moveRead _) ?_)
  · refine (congrArg PlanesEmbedding.toHom (comp_assoc _ _ _).symm).trans
      ((PlanesEmbedding.toHom_comp _ _).trans ?_)
    rw [drop_one_comp_swap]
    rfl
  · exact V.planesComp_two (planesMor_spreadConfig _) _ (planesMor_spreadConfig _) _ _ _ rfl
      (relabelRead_eq_castRead σ ψ _) rfl _ _

/-- The straight path to the unit on the left is the inverse left unitor. -/
theorem unit_left_planes (x : Fin 1 → A) :
    ((moveRead (planesPath (φ := 𝟙 (planes 1))
          (φ' := CategoryStruct.comp (Y := planes 2) unitLeftMap.toHom mulMap.toHom)
          planesLeftUnitPath.{u₀})
        (V.planesComp (unitLeftRead σ ψ) (mulRead σ ψ) rfl)).hom.app x 0 : _ ⟶ _) =
      (castRead (planesMor_id.{u₀} 1) (idAt σ ψ 1)).hom.app x 0 ≫ (λ_ (x 0)).inv :=
  app_triangle (b := CategoryStruct.comp (Y := planes 2) unitLeftMap.toHom mulMap.toHom)
    (c := 𝟙 (planes 1)) (L' := 𝟭 _) (R' := idAt σ ψ 1)
    (pathClass_growRight growRightPath.{u₀} unitLeftStartPath planesLeftUnitPath
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    planesMor_unitLeft (planesMor_id 1)
    ((planesPath growRightPath.{u₀}).cast planesMor_unitLeft.symm (planesMor_id 1).symm)
    (fun _ => rfl) V.planesComp_unitLeftRead x (λ_ (x 0))
    (V.unit_left_top _ (fun t => planesMor_spreadConfig
      ((DiscMotion.grow 0 1 norm_one).config t)) x)

/-- The straight path to the unit on the right is the inverse right unitor. -/
theorem unit_right_planes (x : Fin 1 → A) :
    ((moveRead (planesPath (φ := 𝟙 (planes 1))
          (φ' := CategoryStruct.comp (Y := planes 2) unitRightMap.toHom mulMap.toHom)
          planesRightUnitPath.{u₀})
        (V.planesComp V.unitRightRead (mulRead σ ψ) rfl)).hom.app x 0 : _ ⟶ _) =
      (castRead (planesMor_id.{u₀} 1) (idAt σ ψ 1)).hom.app x 0 ≫ (ρ_ (x 0)).inv ≫
        eqToHom (unitRight_label x) :=
  app_triangle (b := CategoryStruct.comp (Y := planes 2) unitRightMap.toHom mulMap.toHom)
    (c := 𝟙 (planes 1)) (L' := 𝟭 _) (R' := idAt σ ψ 1)
    (pathClass_growLeft growLeftPath.{u₀} unitRightStartPath planesRightUnitPath
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    planesMor_unitRight (planesMor_id 1)
    ((planesPath growLeftPath.{u₀}).cast planesMor_unitRight.symm (planesMor_id 1).symm)
    (fun _ => rfl) V.planesComp_unitRightRead x (eqToIso (unitRight_label x).symm ≪≫ ρ_ (x 0))
    (V.unit_right_top _ (fun t => planesMor_spreadConfig
      ((DiscMotion.grow 0 (-1) (by simp)).config t)) x)

end ValComparison

end FactorizationHomology.Bridge.HalfPlane

end

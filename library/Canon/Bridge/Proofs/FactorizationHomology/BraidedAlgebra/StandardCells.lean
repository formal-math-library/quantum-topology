/-
The values of the data on half planes at the standard morphisms of planes, as identifications.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesCells

/-!
# Standard identifications

The readings at the standard morphisms of planes give identifications with the tensor product, the
unit and the selections.  A reading moved along an isotopy and followed by another is the composite
moved along the composed isotopy, so composites with projections are compared at configurations.

## Main definitions

* `HalfPlane.ValComparison.mulCell`, `emptyCell`, `firstCell` and the others.

## Main results

* `planesMor_configHom`, `mulLeftRead_eq`, …: the standard readings as casts and moves of the
  readings at generators.
* `agrees_planesComp`, `agrees_planesComp_pair`, `agrees_planesComp_triple`: composites of casts.
* `planesComp_moveRead_left`, `planesComp_moveRead_right`: composites of moved readings.
-/

universe w u₀

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

open Disk2Op PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [BalancedBraided A.carrier]
  {σ : DiscCocone k A.carrier A.carrier orientation} {ψ : σ.oneDisc whole ≅ 𝟭 A.carrier}

/-- The first two of three planes. -/
theorem isInert_twoIndex {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    Mor.IsInert (FamPseudo.twoIndex i j) := fun b => by
  refine ⟨(![i, j] : Fin 2 → Fin n) b, ?_, fun a ha => ?_⟩
  · fin_cases b <;> simp [FamPseudo.twoIndex, h.symm]
  · exact FamPseudo.twoIndex_inj a _ b ha (by fin_cases b <;> simp [FamPseudo.twoIndex, h.symm])

theorem isInert_none {m : ℕ} : Mor.IsInert (fun _ : Fin m => (none : Option (Fin 0))) :=
  fun b => b.elim0

/-- A selection of planes is a renumbering. -/
theorem planesMor_selectHom {m n : ℕ} (q : Fin m → Option (Fin n)) (h : Mor.IsInert q) (h₀ h₁) :
    planesMor (selectHom (X := planes.{w + 1} m) (Y := planes.{w + 1} n) q h₀ h₁) =
      Mor.inert q h :=
  planesMor_eq_inert _ _ _ (fun i hi => selectComponent_eq_none (h₀ i) hi)
    fun i _ hi => selectComponent_eq_some (h₀ i) hi

/-- A configuration of round discs on planes. -/
theorem planesMor_configHom {m n : ℕ} (c : DiscConfiguration m n) :
    planesMor (configHom.{w + 1} c) = Mor.ofConfig c :=
  planesMor_spreadConfig c

/-- A renumbering configuration on planes. -/
theorem planesMor_configHom_relabel {r : ℕ} (τ : Equiv.Perm (Fin r)) :
    planesMor (configHom.{w + 1} (DiscConfiguration.relabel τ)) = relabelMor τ :=
  (planesMor_spreadConfig _).trans (ofConfig_relabel τ)

/-- The exchange of two planes as a configuration. -/
theorem swapMap_toHom_eq : swapMap.toHom.{w + 1} =
    configHom (DiscConfiguration.relabel (swapFirst 0)) :=
  congrArg PlanesEmbedding.toHom spreadConfig_relabel_swapFirst.symm

/-- The exchange of two planes is a renumbering. -/
theorem planesMor_swapMap : planesMor swapMap.toHom.{w + 1} = relabelMor (swapFirst 0) :=
  (congrArg planesMor swapMap_toHom_eq).trans (planesMor_configHom_relabel _)

/-- The unit of planes is a forgetting. -/
theorem planesMor_unitMap : planesMor unitMap.toHom.{w + 1} = dropMor 0 :=
  (congrArg planesMor (congrArg PlanesEmbedding.toHom spreadConfig_drop_zero).symm).trans
    (planesMor_spreadConfig _)

/-- The unit put on the left of a plane is a forgetting. -/
theorem planesMor_unitLeftMap : planesMor unitLeftMap.toHom.{w + 1} = dropMor 1 :=
  (congrArg planesMor (congrArg PlanesEmbedding.toHom spreadConfig_drop_one).symm).trans
    (planesMor_spreadConfig _)

theorem mulRead_eq : mulRead σ ψ = moveRead (planesPath pairBack.{w + 1})
    (castRead (planesMor_configHom (DiscConfiguration.pair 0)) (mergeAt σ ψ 0)) :=
  rfl

theorem mulLeftRead_eq : mulLeftRead σ ψ = moveRead (planesPath mulLeftBack.{w + 1})
    (castRead (planesMor_configHom (DiscConfiguration.pair 1)) (mergeAt σ ψ 1)) :=
  rfl

theorem relabelRead_eq {r : ℕ} (τ : Equiv.Perm (Fin r)) :
    relabelRead σ ψ τ = castRead (planesMor_configHom_relabel.{w} τ) (relabelAtMor σ ψ τ) :=
  castRead_castRead (planesMor_spreadConfig _) (ofConfig_relabel τ) _

theorem unitRead_eq : unitRead σ ψ = castRead planesMor_unitMap.{w} (dropAt σ ψ 0) :=
  castRead_castRead _ _ _

theorem unitLeftRead_eq : unitLeftRead σ ψ = castRead planesMor_unitLeftMap.{w} (dropAt σ ψ 1) :=
  castRead_castRead _ _ _

theorem ValComparison.mulRightRead_eq (V : ValComparison σ ψ) :
    V.mulRightRead = moveRead (planesPath mulRightBack.{w + 1})
      (V.planesComp (castRead (planesMor_configHom_relabel (rotateThree 0))
          (relabelAtMor σ ψ (rotateThree 0)))
        (V.planesComp (castRead (planesMor_configHom (DiscConfiguration.pair 1)) (mergeAt σ ψ 1))
          (castRead (planesMor_configHom_relabel (swapFirst 0)) (relabelAtMor σ ψ (swapFirst 0)))
          rfl) rfl) :=
  congrArg₂ (fun a b => moveRead (planesPath mulRightBack.{w + 1}) (V.planesComp a
      (V.planesComp (configRead _ (mergeAt σ ψ 1)) b rfl) rfl))
    (relabelRead_eq (rotateThree 0)) (relabelRead_eq (swapFirst 0))

theorem unitRightMap_toHom_eq : configHom.{w + 1} (DiscConfiguration.drop 1) ≫
    configHom (DiscConfiguration.relabel (swapFirst 0)) = unitRightMap.toHom :=
  (PlanesEmbedding.toHom_comp _ _).symm.trans (congrArg PlanesEmbedding.toHom drop_one_comp_swap)

theorem ValComparison.unitRightRead_eq (V : ValComparison σ ψ) :
    V.unitRightRead = V.planesComp
      (castRead (planesMor_configHom (DiscConfiguration.drop 1)) (dropAt σ ψ 1))
      (castRead (planesMor_configHom_relabel (swapFirst 0)) (relabelAtMor σ ψ (swapFirst 0)))
      unitRightMap_toHom_eq :=
  congrArg (fun b => V.planesComp (configRead _ (dropAt σ ψ 1)) b unitRightMap_toHom_eq)
    (relabelRead_eq (swapFirst 0))

/-- The comparison at an identity is the cast of the reading at the identity. -/
theorem heq_cellApp_unitCell {n : ℕ} {f : Mor n n} (hf : f = Mor.id n) (x : Fin n → A.carrier)
    (j : Fin n) :
    HEq (cellApp (unitCell σ ψ f hf) x j) ((castRead hf (idAt σ ψ n)).hom.app x j) := by
  subst hf
  rw [castRead_rfl]
  exact heq_of_eq (congrFun (cellApp_unitCell x) j)

namespace ValComparison

variable (V : ValComparison σ ψ) {l m n p r : ℕ}

/-- A composite of casts of readings agrees with the composite. -/
theorem agrees_planesComp {φ : planes.{w + 1} m ⟶ planes.{w + 1} n}
    {χ : planes.{w + 1} n ⟶ planes.{w + 1} 1} {f : Mor m n} {g : Mor n 1}
    (hf : planesMor φ = f) (hg : planesMor χ = g)
    {L : (Fin m → A.carrier) ⥤ (Fin n → A.carrier)}
    {M : (Fin n → A.carrier) ⥤ (Fin 1 → A.carrier)}
    (a : (Val σ m n).obj ⟨f⟩ ≅ L) (b : (Val σ n 1).obj ⟨g⟩ ≅ M) :
    Agrees (V.planesComp (castRead hf a) (castRead hg b) (rfl : φ ≫ χ = _))
      (V.readComp a b) := by
  rw [V.planesComp_castRead]
  exact agrees_castRead _ _

/-- Two readings composed and followed by a third. -/
theorem agrees_planesComp_pair {φ : planes.{w + 1} l ⟶ planes.{w + 1} m}
    {χ : planes.{w + 1} m ⟶ planes.{w + 1} n} {θ : planes.{w + 1} l ⟶ planes.{w + 1} n}
    {π : planes.{w + 1} n ⟶ planes.{w + 1} 1} {f : Mor l m} {g : Mor m n} {h : Mor n 1}
    (hf : planesMor φ = f) (hg : planesMor χ = g) (hh : planesMor π = h)
    {L : (Fin l → A.carrier) ⥤ (Fin m → A.carrier)}
    {M : (Fin m → A.carrier) ⥤ (Fin n → A.carrier)}
    {N : (Fin n → A.carrier) ⥤ (Fin 1 → A.carrier)}
    (a : (Val σ l m).obj ⟨f⟩ ≅ L) (b : (Val σ m n).obj ⟨g⟩ ≅ M) (c : (Val σ n 1).obj ⟨h⟩ ≅ N)
    (e : φ ≫ χ = θ) :
    Agrees (V.planesComp (V.planesComp (castRead hf a) (castRead hg b) e) (castRead hh c)
      (rfl : θ ≫ π = _)) (V.readComp a (V.readComp b c)) := by
  rw [V.planesComp_castRead, V.planesComp_castRead, V.readComp_readComp, castRead_castRead]
  intro x
  exact ⟨rfl, (agrees_castRead _ _ x).2⟩

/-- Three readings composed and followed by a fourth. -/
theorem agrees_planesComp_triple {φ : planes.{w + 1} l ⟶ planes.{w + 1} m}
    {χ : planes.{w + 1} m ⟶ planes.{w + 1} n} {ξ : planes.{w + 1} n ⟶ planes.{w + 1} p}
    {θ : planes.{w + 1} l ⟶ planes.{w + 1} p}
    {π : planes.{w + 1} p ⟶ planes.{w + 1} 1} {f : Mor l m} {g : Mor m n} {h : Mor n p}
    {i : Mor p 1} (hf : planesMor φ = f) (hg : planesMor χ = g) (hh : planesMor ξ = h)
    (hi : planesMor π = i) {L : (Fin l → A.carrier) ⥤ (Fin m → A.carrier)}
    {M : (Fin m → A.carrier) ⥤ (Fin n → A.carrier)}
    {N : (Fin n → A.carrier) ⥤ (Fin p → A.carrier)}
    {O : (Fin p → A.carrier) ⥤ (Fin 1 → A.carrier)}
    (a : (Val σ l m).obj ⟨f⟩ ≅ L) (b : (Val σ m n).obj ⟨g⟩ ≅ M) (c : (Val σ n p).obj ⟨h⟩ ≅ N)
    (d : (Val σ p 1).obj ⟨i⟩ ≅ O) (e : φ ≫ χ ≫ ξ = θ) :
    Agrees (V.planesComp (V.planesComp (castRead hf a)
        (V.planesComp (castRead hg b) (castRead hh c) rfl) e) (castRead hi d)
      (rfl : θ ≫ π = _)) (V.readComp a (V.readComp b (V.readComp c d))) := by
  rw [V.planesComp_castRead hg hh, V.planesComp_castRead, V.planesComp_castRead,
    V.readComp_readComp, castRead_castRead, V.readComp_readComp, V.readComp_castRead_right,
    castRead_castRead]
  intro x
  exact ⟨rfl, (agrees_castRead _ _ x).2⟩

/-- A moved reading followed by another is the composite moved. -/
theorem planesComp_moveRead_left {φ φ' : planes.{w + 1} l ⟶ planes.{w + 1} m} (γ : Path φ φ')
    {χ : planes.{w + 1} m ⟶ planes.{w + 1} n} {L : (Fin l → A.carrier) ⥤ (Fin m → A.carrier)}
    {M : (Fin m → A.carrier) ⥤ (Fin n → A.carrier)}
    (a : (Val σ l m).obj ⟨planesMor φ'⟩ ≅ L) (b : (Val σ m n).obj ⟨planesMor χ⟩ ≅ M) :
    V.planesComp (moveRead (planesPath γ) a) b (rfl : φ ≫ χ = _) =
      moveRead (planesPath (pathPostcomp continuousComp_surfaceFam γ χ rfl rfl))
        (V.planesComp a b (rfl : φ' ≫ χ = _)) := by
  refine Eq.trans ?_ (V.planesComp_move γ (Path.refl χ) _ (fun _ => rfl) rfl rfl a b).symm
  rw [show planesPath (Path.refl χ) = Path.refl (planesMor χ) from Path.ext rfl, moveRead_refl]

/-- A reading followed by a moved one is the composite moved. -/
theorem planesComp_moveRead_right {φ : planes.{w + 1} l ⟶ planes.{w + 1} m}
    {χ χ' : planes.{w + 1} m ⟶ planes.{w + 1} n} (δ : Path χ χ')
    {L : (Fin l → A.carrier) ⥤ (Fin m → A.carrier)}
    {M : (Fin m → A.carrier) ⥤ (Fin n → A.carrier)}
    (a : (Val σ l m).obj ⟨planesMor φ⟩ ≅ L) (b : (Val σ m n).obj ⟨planesMor χ'⟩ ≅ M) :
    V.planesComp a (moveRead (planesPath δ) b) (rfl : φ ≫ χ = _) =
      moveRead (planesPath (pathPrecomp continuousComp_surfaceFam φ δ rfl rfl))
        (V.planesComp a b (rfl : φ ≫ χ' = _)) := by
  refine Eq.trans ?_ (V.planesComp_move (Path.refl φ) δ _ (fun _ => rfl) rfl rfl a b).symm
  rw [show planesPath (Path.refl φ) = Path.refl (planesMor φ) from Path.ext rfl, moveRead_refl]

/-- A composite is the same as an identification whose components are those of a reading that
agrees with it. -/
theorem sameCell_composite_of_agrees {φ : planes.{w + 1} m ⟶ planes.{w + 1} n}
    {χ : planes.{w + 1} n ⟶ planes.{w + 1} 1} {θ : planes.{w + 1} m ⟶ planes.{w + 1} 1}
    {R : planesPower A m ⟶ planesPower A n} {S : planesPower A n ⟶ planesPower A 1}
    {T : planesPower A m ⟶ planesPower A 1}
    {hR : PrOp.Fam.Hom.index R = Fam.Hom.index φ} {hS : PrOp.Fam.Hom.index S = Fam.Hom.index χ}
    {L : (Fin m → A.carrier) ⥤ (Fin n → A.carrier)}
    {M : (Fin n → A.carrier) ⥤ (Fin 1 → A.carrier)}
    {N : (Fin m → A.carrier) ⥤ (Fin 1 → A.carrier)}
    {a : (Val σ m n).obj ⟨planesMor φ⟩ ≅ L} {b : (Val σ n 1).obj ⟨planesMor χ⟩ ≅ M}
    {c : (Val σ m 1).obj ⟨planesMor θ⟩ ≅ N} {hL : L = PrOp.Fam.Hom.functor R}
    {hM : M = PrOp.Fam.Hom.functor S} (u : (V.planesPseudo.val m 1).obj ⟨θ⟩ ⟶ T)
    (hu : ∀ x, N.obj x 0 = (PrOp.Fam.Hom.functor T).obj x 0 ∧
      HEq (cellApp u x 0) (c.hom.app x 0))
    (e : φ ≫ χ = θ) (h : Agrees (V.planesComp a b (rfl : φ ≫ χ = _)) c) :
    V.planesPseudo.SameCell (V.planesPseudo.composite (V.cellOf hR a hL) (V.cellOf hS b hM)) u :=
  V.sameCell_of_agree _ _ e fun x =>
    have hc := V.cellApp_composite hR hS a b hL hM x 0
    ⟨hc.1.trans ((h x).1.trans (hu x).1), hc.2.trans ((h x).2.trans (hu x).2.symm)⟩

/-- A composite is the same as an identification with a reading that agrees. -/
theorem sameCell_composite_cellOf {φ : planes.{w + 1} m ⟶ planes.{w + 1} n}
    {χ : planes.{w + 1} n ⟶ planes.{w + 1} 1} {θ : planes.{w + 1} m ⟶ planes.{w + 1} 1}
    {R : planesPower A m ⟶ planesPower A n} {S : planesPower A n ⟶ planesPower A 1}
    {T : planesPower A m ⟶ planesPower A 1}
    {hR : PrOp.Fam.Hom.index R = Fam.Hom.index φ} {hS : PrOp.Fam.Hom.index S = Fam.Hom.index χ}
    {hT : PrOp.Fam.Hom.index T = Fam.Hom.index θ}
    {L : (Fin m → A.carrier) ⥤ (Fin n → A.carrier)}
    {M : (Fin n → A.carrier) ⥤ (Fin 1 → A.carrier)}
    {N : (Fin m → A.carrier) ⥤ (Fin 1 → A.carrier)}
    {a : (Val σ m n).obj ⟨planesMor φ⟩ ≅ L} {b : (Val σ n 1).obj ⟨planesMor χ⟩ ≅ M}
    {c : (Val σ m 1).obj ⟨planesMor θ⟩ ≅ N} {hL : L = PrOp.Fam.Hom.functor R}
    {hM : M = PrOp.Fam.Hom.functor S} {hN : N = PrOp.Fam.Hom.functor T} (e : φ ≫ χ = θ)
    (h : Agrees (V.planesComp a b (rfl : φ ≫ χ = _)) c) :
    V.planesPseudo.SameCell (V.planesPseudo.composite (V.cellOf hR a hL) (V.cellOf hS b hM))
      (V.cellOf hT c hN) :=
  V.sameCell_composite_of_agrees _ (fun x => V.cellApp_cellOf hT c hN x 0) e h

/-- Composites with readings that agree are the same. -/
theorem sameCell_composite_composite {φ : planes.{w + 1} m ⟶ planes.{w + 1} n}
    {χ : planes.{w + 1} n ⟶ planes.{w + 1} 1} {φ' : planes.{w + 1} m ⟶ planes.{w + 1} r}
    {χ' : planes.{w + 1} r ⟶ planes.{w + 1} 1}
    {R : planesPower A m ⟶ planesPower A n} {S : planesPower A n ⟶ planesPower A 1}
    {R' : planesPower A m ⟶ planesPower A r} {S' : planesPower A r ⟶ planesPower A 1}
    {hR : PrOp.Fam.Hom.index R = Fam.Hom.index φ} {hS : PrOp.Fam.Hom.index S = Fam.Hom.index χ}
    {hR' : PrOp.Fam.Hom.index R' = Fam.Hom.index φ'}
    {hS' : PrOp.Fam.Hom.index S' = Fam.Hom.index χ'}
    {L : (Fin m → A.carrier) ⥤ (Fin n → A.carrier)}
    {M : (Fin n → A.carrier) ⥤ (Fin 1 → A.carrier)}
    {L' : (Fin m → A.carrier) ⥤ (Fin r → A.carrier)}
    {M' : (Fin r → A.carrier) ⥤ (Fin 1 → A.carrier)}
    {a : (Val σ m n).obj ⟨planesMor φ⟩ ≅ L} {b : (Val σ n 1).obj ⟨planesMor χ⟩ ≅ M}
    {a' : (Val σ m r).obj ⟨planesMor φ'⟩ ≅ L'} {b' : (Val σ r 1).obj ⟨planesMor χ'⟩ ≅ M'}
    {hL : L = PrOp.Fam.Hom.functor R} {hM : M = PrOp.Fam.Hom.functor S}
    {hL' : L' = PrOp.Fam.Hom.functor R'} {hM' : M' = PrOp.Fam.Hom.functor S'}
    (e : φ ≫ χ = φ' ≫ χ')
    (h : Agrees (V.planesComp a b (rfl : φ ≫ χ = _)) (V.planesComp a' b' (rfl : φ' ≫ χ' = _))) :
    V.planesPseudo.SameCell (V.planesPseudo.composite (V.cellOf hR a hL) (V.cellOf hS b hM))
      (V.planesPseudo.composite (V.cellOf hR' a' hL') (V.cellOf hS' b' hM')) :=
  V.sameCell_of_agree _ _ e fun x =>
    have hc := V.cellApp_composite hR hS a b hL hM x 0
    have hd := V.cellApp_composite hR' hS' a' b' hL' hM' x 0
    ⟨hc.1.trans ((h x).1.trans hd.1.symm), hc.2.trans ((h x).2.trans hd.2.symm)⟩

/-- The reading at the identity is the identification of the identity. -/
theorem cellApp_unit (x : Fin n → A.carrier) (j : Fin n) :
    HEq (cellApp (V.planesPseudo.unit n) x j)
      ((castRead (planesMor_id.{w + 1} n) (idAt σ ψ n)).hom.app x j) :=
  heq_cellApp_unitCell (planesMor_id.{w + 1} n) x j

/-- A composite is the same as the identification of the identity when the readings agree. -/
theorem sameCell_composite_unit {φ : planes.{w + 1} 1 ⟶ planes.{w + 1} n}
    {χ : planes.{w + 1} n ⟶ planes.{w + 1} 1} {R : planesPower A 1 ⟶ planesPower A n}
    {S : planesPower A n ⟶ planesPower A 1}
    {hR : PrOp.Fam.Hom.index R = Fam.Hom.index φ} {hS : PrOp.Fam.Hom.index S = Fam.Hom.index χ}
    {L : (Fin 1 → A.carrier) ⥤ (Fin n → A.carrier)}
    {M : (Fin n → A.carrier) ⥤ (Fin 1 → A.carrier)}
    {a : (Val σ 1 n).obj ⟨planesMor φ⟩ ≅ L} {b : (Val σ n 1).obj ⟨planesMor χ⟩ ≅ M}
    {hL : L = PrOp.Fam.Hom.functor R} {hM : M = PrOp.Fam.Hom.functor S} (e : φ ≫ χ = 𝟙 _)
    (h : Agrees (V.planesComp a b (rfl : φ ≫ χ = _))
      (castRead (planesMor_id.{w + 1} 1) (idAt σ ψ 1))) :
    V.planesPseudo.SameCell (V.planesPseudo.composite (V.cellOf hR a hL) (V.cellOf hS b hM))
      (V.planesPseudo.unit 1) :=
  V.sameCell_composite_of_agrees _ (fun x => ⟨rfl, V.cellApp_unit x 0⟩) e h

variable (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))

/-- The identification at the multiplication. -/
def mulCell : (V.planesPseudo.val 2 1).obj ⟨mulMap.toHom⟩ ⟶
    castPower planesTwo_cats rfl (tensorHom A hA) :=
  V.cellOf (by rw [index_castPower]; funext i; fin_cases i <;> rfl)
    (mulRead σ ψ) (functor_tensorHom hA)

/-- The identification at the unit. -/
def emptyCell : (V.planesPseudo.val 0 1).obj ⟨unitMap.toHom⟩ ⟶
    castPower planesZero_cats rfl (PrOp.Fam.unitHom A) :=
  V.cellOf (by rw [index_castPower]; funext i; exact i.elim0)
    (unitRead σ ψ) functor_unitHom

variable (σ ψ) in
/-- The reading at the first two of three planes. -/
def firstRead : (Val σ 3 2).obj ⟨planesMor firstTwoHom.{w}⟩ ≅
    inertLabel (FamPseudo.twoIndex (0 : Fin 3) 1) (isInert_twoIndex (by decide)) :=
  pickRead σ ψ _ _ (planesMor_selectHom _ _ _ _)

/-- The identification at the first two of three planes. -/
def firstCell : (V.planesPseudo.val 3 2).obj ⟨firstTwoHom⟩ ⟶
    castPower planesThree_cats planesTwo_cats (firstTwoCats A) :=
  V.cellOf (by rw [index_castPower, index_selectHom]; rfl)
    (firstRead σ ψ) (functor_firstTwo _ _ rfl rfl)

variable (σ ψ) in
/-- The reading at the last two of three planes. -/
def lastRead : (Val σ 3 2).obj ⟨planesMor lastTwoHom.{w}⟩ ≅
    inertLabel (FamPseudo.twoIndex (1 : Fin 3) 2) (isInert_twoIndex (by decide)) :=
  pickRead σ ψ _ _ (planesMor_selectHom _ _ _ _)

/-- The identification at the last two of three planes. -/
def lastCell : (V.planesPseudo.val 3 2).obj ⟨lastTwoHom⟩ ⟶
    castPower planesThree_cats planesTwo_cats (lastTwoCats A) :=
  V.cellOf (by rw [index_castPower, index_selectHom]; rfl)
    (lastRead σ ψ) (functor_lastTwo _ _ rfl rfl)

variable (σ ψ) in
/-- The reading at no plane. -/
def dropRead : (Val σ 1 0).obj ⟨planesMor dropPlaneHom.{w}⟩ ≅
    inertLabel (fun _ : Fin 1 => none) isInert_none :=
  pickRead σ ψ _ _ (planesMor_selectHom _ _ _ _)

/-- The identification at no plane. -/
def dropCell' : (V.planesPseudo.val 1 0).obj ⟨dropPlaneHom⟩ ⟶
    castPower rfl planesZero_cats (dropCats A) :=
  V.cellOf (by rw [index_castPower, index_selectHom]; rfl)
    (dropRead σ ψ) (functor_dropCats _ _)

/-- The identification at the multiplication of the first two of three planes. -/
def mulLeftCell : (V.planesPseudo.val 3 2).obj ⟨mulLeftMap.toHom⟩ ⟶
    castPower planesThree_cats planesTwo_cats (tensorLeftHom A hA) :=
  V.cellOf (by rw [index_castPower]; funext i; fin_cases i <;> rfl)
    (mulLeftRead σ ψ) (functor_tensorLeft hA)

/-- The identification at the multiplication of the last two of three planes. -/
def mulRightCell : (V.planesPseudo.val 3 2).obj ⟨mulRightMap.toHom⟩ ⟶
    castPower planesThree_cats planesTwo_cats (tensorRightHom A hA) :=
  V.cellOf (by rw [index_castPower]; funext i; fin_cases i <;> rfl)
    V.mulRightRead (functor_tensorRight hA)

/-- The identification at the unit on the left. -/
def unitLeftCell : (V.planesPseudo.val 1 2).obj ⟨unitLeftMap.toHom⟩ ⟶
    castPower rfl planesTwo_cats (PrOp.Fam.unitLeftHom A) :=
  V.cellOf (by rw [index_castPower]; funext i; fin_cases i; rfl)
    (unitLeftRead σ ψ) functor_unitLeft

/-- The identification at the unit on the right. -/
def unitRightCell : (V.planesPseudo.val 1 2).obj ⟨unitRightMap.toHom⟩ ⟶
    castPower rfl planesTwo_cats (PrOp.Fam.unitRightHom A) :=
  V.cellOf (by rw [index_castPower]; funext i; fin_cases i; rfl)
    V.unitRightRead functor_unitRight

/-- The identification at the exchange. -/
def swapCell : (V.planesPseudo.val 2 2).obj ⟨swapMap.toHom⟩ ⟶
    castPower planesTwo_cats planesTwo_cats (PrOp.Fam.Hom.swap A A) :=
  V.cellOf (by rw [index_castPower]; funext i; fin_cases i <;> rfl)
    (castRead planesMor_swapMap (relabelAtMor σ ψ (swapFirst 0)))
    functor_swap

end ValComparison

end FactorizationHomology.Bridge.HalfPlane

end

import Canon.AlgebraicTopology.Spectrum.Symmetric.ShipleyDetection

open CategoryTheory unitInterval

local notation "𝓘" => InducedCategory FinInjOmega FinInjOmega.fin

universe w v u

namespace SymmetricSpectrum.HomotopySetting.ShiftSetting

variable {C : Type u} [Category.{v} C] {S : HomotopySetting.{w} C} (T : ShiftSetting S)

/-- The triangle commutes starting at `π_{1+k} X`: `◁`, then `S¹ ∧ −`, then `(λ̂_X)_*` is the
identity. -/
theorem inductionIso_hom_suspIso_hom_map_lambdaHat (k : ℤ) (X : C) :
    (T.inductionIso k X).hom ≫ (S.suspIso k (T.induction.obj X)).hom ≫
      (S.trueHomotopy (1 + k)).map (T.lambdaHat X) = 𝟙 _ := by
  have : IsIso ((S.trueHomotopy (1 + k)).map (T.lambdaHat X)) :=
    S.isIso_naive (1 + k) _ (S.stableEquivalence_Q _ (T.stableEquivalence_lambdaHat X))
      (S.isOmegaSpectrum_Q _) (S.isOmegaSpectrum_Q _)
  simp only [inductionIso, Functor.comp_obj, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc]
  exact (asIso _).inv_hom_id

/-- The triangle commutes starting at `π_k(◁X)`: `S¹ ∧ −`, then `(λ̂_X)_*`, then `◁` is the
identity. -/
theorem suspIso_hom_map_lambdaHat_inductionIso_hom (k : ℤ) (X : C) :
    (S.suspIso k (T.induction.obj X)).hom ≫ (S.trueHomotopy (1 + k)).map (T.lambdaHat X) ≫
      (T.inductionIso k X).hom = 𝟙 _ := by
  rw [← Category.assoc]
  exact (T.inductionIso k X).inv_hom_id

/-- `λ̂` is natural, `(S¹ ∧ ◁f) ≫ λ̂_Y = λ̂_X ≫ f`. -/
theorem susp_map_induction_map_lambdaHat {X Y : C} (f : X ⟶ Y) :
    S.susp.map (T.induction.map f) ≫ T.lambdaHat Y = T.lambdaHat X ≫ f := by
  have h := T.inductionSusp.inv.naturality f
  simp only [Functor.comp_map] at h
  rw [lambdaHat, lambdaHat, ← Category.assoc, h, Category.assoc, Category.assoc,
    ← Adjunction.homEquiv_naturality_left_symm, T.lambda.naturality,
    Adjunction.homEquiv_naturality_right_symm]

/-- The induction isomorphism is natural in `X`: `◁_Y ∘ π_{1+k}(f) = π_k(◁f) ∘ ◁_X`. -/
theorem inductionIso_hom_naturality (k : ℤ) {X Y : C} (f : X ⟶ Y) :
    (T.inductionIso k X).hom ≫ (S.trueHomotopy k).map (T.induction.map f) =
      (S.trueHomotopy (1 + k)).map f ≫ (T.inductionIso k Y).hom := by
  have hinv : (S.trueHomotopy k).map (T.induction.map f) ≫ (T.inductionIso k Y).inv =
      (T.inductionIso k X).inv ≫ (S.trueHomotopy (1 + k)).map f := by
    simp only [inductionIso, Iso.trans_inv, Iso.symm_inv]
    change _ ≫ (S.trueSusp k).app _ ≫ (S.trueHomotopy (1 + k)).map (T.lambdaHat Y) =
      ((S.trueSusp k).app _ ≫ (S.trueHomotopy (1 + k)).map (T.lambdaHat X)) ≫ _
    rw [← Category.assoc, (S.trueSusp k).naturality, Category.assoc, Category.assoc,
      Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp,
      susp_map_induction_map_lambdaHat]
  rw [← cancel_mono (T.inductionIso k Y).inv, Category.assoc, hinv, Iso.hom_inv_id_assoc,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Degenerate case: `π_k(◁X)` is trivial exactly when `π_{1+k} X` is. -/
theorem isZero_trueHomotopy_induction_iff (k : ℤ) (X : C) :
    Limits.IsZero ((S.trueHomotopy k).obj (T.induction.obj X)) ↔
      Limits.IsZero ((S.trueHomotopy (1 + k)).obj X) :=
  ⟨fun h => h.of_iso (T.inductionIso k X), fun h => h.of_iso (T.inductionIso k X).symm⟩

/-- In degree `k = 0` the sign `(-1)^{k+1}` is `-1`: `sh! = -ε_* ∘ ◁`. -/
theorem shiftHom_zero (X : C) :
    T.shiftHom 0 X = -(eqToHom (by rw [add_comm]) ≫ (T.inductionIso 0 (T.shift.obj X)).hom ≫
      (S.trueHomotopy 0).map (T.adj.counit.app X)) := by
  have h : ((0 : ℤ) + 1).negOnePow = -1 := by simp only [zero_add, Int.negOnePow_one]
  rw [shiftHom, h, Units.val_neg, Units.val_one, neg_smul, one_smul]

/-- In degree `k = -1` the sign `(-1)^{k+1}` is `+1`: `sh! = ε_* ∘ ◁`. -/
theorem shiftHom_neg_one (X : C) :
    T.shiftHom (-1) X = eqToHom (by rw [add_comm]) ≫
      (T.inductionIso (-1) (T.shift.obj X)).hom ≫
        (S.trueHomotopy (-1)).map (T.adj.counit.app X) := by
  have h : ((-1 : ℤ) + 1).negOnePow = 1 := by
    simp only [Int.reduceNeg, neg_add_cancel, Int.negOnePow_zero]
  rw [shiftHom, h, Units.val_one, one_smul]

/-- The replacement functor `Q` with `η : X → QX` (Proposition 4.39) is a detection
functor. -/
theorem isDetectionFunctor_Q : T.IsDetectionFunctor S.Q := by
  unfold IsDetectionFunctor IsSemistable
  refine ⟨fun X k => T.isIso_naive_lambda k (S.isOmegaSpectrum_Q X), ?_⟩
  refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ?_)
  unfold NaturalStableEquivalence
  exact ⟨S.η, S.stableEquivalence_η⟩

/-- The identity functor is a detection functor exactly when every object is semistable. -/
theorem isDetectionFunctor_id_iff : T.IsDetectionFunctor (𝟭 C) ↔ ∀ X, T.IsSemistable X := by
  unfold IsDetectionFunctor
  exact ⟨fun h => h.1, fun h => ⟨h, Relation.EqvGen.refl _⟩⟩

/-- A detection functor `D` does not change true homotopy groups: `π_k(DX) ≅ π_k X`. -/
theorem nonempty_iso_trueHomotopy_of_isDetectionFunctor {D : C ⥤ C}
    (hD : T.IsDetectionFunctor D) (k : ℤ) (X : C) :
    Nonempty ((S.trueHomotopy k).obj (D.obj X) ≅ (S.trueHomotopy k).obj X) := by
  unfold IsDetectionFunctor at hD
  have key : ∀ F G : C ⥤ C, Relation.EqvGen S.NaturalStableEquivalence F G →
      ∀ X, Nonempty ((S.trueHomotopy k).obj (F.obj X) ≅ (S.trueHomotopy k).obj (G.obj X)) := by
    intro F G h
    induction h with
    | rel F G h =>
      obtain ⟨τ, hτ⟩ := h
      intro X
      have : IsIso ((S.trueHomotopy k).map (τ.app X)) :=
        S.isIso_naive k _ (S.stableEquivalence_Q _ (hτ X)) (S.isOmegaSpectrum_Q _)
          (S.isOmegaSpectrum_Q _)
      exact ⟨asIso ((S.trueHomotopy k).map (τ.app X))⟩
    | refl F => exact fun X => ⟨Iso.refl _⟩
    | symm F G _ ih => exact fun X => ⟨(ih X).some.symm⟩
    | trans F G H _ _ ih₁ ih₂ => exact fun X => ⟨(ih₁ X).some ≪≫ (ih₂ X).some⟩
  exact key D (𝟭 C) hD.2 X

end SymmetricSpectrum.HomotopySetting.ShiftSetting

namespace SymmetricSpectrum.ShipleyDetectionSanity

open MonoidalCategory Simplicial

/-- The realisation of the one-point simplicial set is a point (it is `|Δ[0]| ≅ Δ⁰`). -/
theorem subsingleton_toTop_tensorUnit : Subsingleton (SSet.toTop.{u}.obj (𝟙_ SSet.{u})) := by
  let e : 𝟙_ SSet.{u} ≅ Δ[0] :=
    Limits.IsTerminal.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
      SSet.stdSimplex.isTerminalObj₀
  let e' := SSet.toTop.mapIso e ≪≫ SSet.toTopSimplex.app ⦋0⦌
  exact ⟨fun a b => (TopCat.homeoOfIso e').injective (Subsingleton.elim _ _)⟩

end SymmetricSpectrum.ShipleyDetectionSanity

namespace FinInjOmega

/-- The standard inclusion `ι : 2 → 3` sends `1` to `1` (the first `n` coordinates, not the
last). -/
theorem stdIncl_two_one_hom_one : (show Fin 2 ↪ Fin 3 from (stdIncl 2 1).hom) 1 = 1 := rfl

/-- `ι : 1 → 2` is Mathlib's `InducedCategory.homMk` of `Fin.castAddEmb`, `0 ↦ 0`. -/
theorem stdIncl_one_one_eq_homMk :
    stdIncl 1 1 = InducedCategory.homMk (show fin 1 ⟶ fin (1 + 1) from Fin.castAddEmb 1) := rfl

/-- The transposition `(0 1) ∈ Σ₂` as a morphism of `I` sends `0` to `1`. -/
theorem permHom_swap_hom_zero :
    (show Fin 2 ↪ Fin 2 from (permHom (Equiv.swap (0 : Fin 2) 1)).hom) 0 = 1 := rfl

/-- `(0 1)` as a morphism of `I` is Mathlib's `InducedCategory.homMk` of the transposition. -/
theorem permHom_swap_eq_homMk :
    permHom (Equiv.swap (0 : Fin 2) 1) =
      InducedCategory.homMk (show fin 2 ⟶ fin 2 from (Equiv.swap (0 : Fin 2) 1).toEmbedding) := rfl

end FinInjOmega

namespace SSet

open Simplicial

/-- The vertex `1` of `Δ[1]`, realised and read on the loop coordinate `|Δ[1]| ≅ I`, is `1`. -/
theorem realizationInterval_realizationVertex_one :
    realizationInterval.{u} (realizationVertex (SSet.stdSimplex.obj₀Equiv.symm 1)) = 1 := by
  unfold realizationInterval realizationVertex
  have hy : yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.{u}.symm 1) =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hy, ← ConcreteCategory.comp_apply]
  have hn : toTop.map (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) ≫
      toTopSimplex.hom.app ⦋1⦌ =
        toTopSimplex.hom.app ⦋0⦌ ≫
          SimplexCategory.toTop.{u}.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :=
    toTopSimplex.{u}.hom.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
  rw [hn, ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply _ (toTopSimplex.hom.app ⦋0⦌), Iso.inv_hom_id_app]
  apply Subtype.ext
  simp only [stdSimplexHomeomorphUnitInterval, stdSimplexEquivIcc, Fin.isValue,
    SimplexCategory.toTop₀, Nat.reduceAdd, SimplexCategory.toTop, Functor.comp_obj,
    SimplexCategory.const, Functor.comp_map, TopCat.hom_id, Homeomorph.homeomorph_mk_coe,
    Equiv.coe_fn_mk, Set.Icc.coe_one]
  have h : ∀ s : _root_.stdSimplex ℝ (Fin 1), s = _root_.stdSimplex.vertex 0 :=
    fun s => Subsingleton.elim _ _
  change (_root_.stdSimplex.map (fun _ : Fin 1 => (1 : Fin 2)) (ULift.down _) : Fin 2 → ℝ) 1 = 1
  have key : ∀ s : _root_.stdSimplex ℝ (Fin 1),
      (_root_.stdSimplex.map (fun _ : Fin 1 => (1 : Fin 2)) s : Fin 2 → ℝ) 1 = 1 := fun s => by
    rw [h s, _root_.stdSimplex.map_vertex]
    simp only [Fin.isValue, _root_.stdSimplex.vertex_coe, Pi.single_eq_same]
  exact key _

/-- The realisation `|f|` of a map of simplicial sets sends the point of a vertex `x` to the point
of the vertex `f(x)`. -/
theorem toTop_map_realizationVertex {K L : SSet.{u}} (f : K ⟶ L) (x : K _⦋0⦌) :
    (SSet.toTop.map f).hom (realizationVertex x) = realizationVertex (f.app _ x) := by
  unfold realizationVertex
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  congr 3
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end SSet

namespace SymmetricSpectrum.DetectionDiagram

variable (P : DetectionDiagram.{u}) (X : SSet.SymmetricSpectrum.{u})

/-- Independence of the choice of `γ`: `(1_n + τ)_* ∘ ι_* = ι_*` for `τ ∈ Σₘ`. -/
theorem map_stdIncl_comp_map_permHom (n m : ℕ) (τ : Equiv.Perm (Fin m)) :
    (P.diagram.obj X).map (FinInjOmega.stdIncl n m) ≫
      (P.diagram.obj X).map (FinInjOmega.permHom (Equiv.Perm.blockSum n m (1, τ))) =
        (P.diagram.obj X).map (FinInjOmega.stdIncl n m) := by
  rw [← Functor.map_comp]
  congr 1
  apply InducedCategory.hom_ext
  apply Function.Embedding.ext
  show ∀ j : Fin n, Equiv.Perm.blockSum n m (1, τ) (Fin.castAdd m j) = Fin.castAdd m j
  intro j
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, Equiv.Perm.one_apply]

/-- The identity of `Σₙ` acts trivially by conjugation: permuting no loop coordinates and acting
by `1` on `Xₙ` is the identity of `Ωⁿ Σ^∞|Xₙ|`. -/
theorem loopAct_one_comp_map_suspLevelAct_one (n : ℕ) :
    (P.loopAct n 1).app ((P.suspLevel n).obj X) ≫
      (iterPre P.loop n).map ((P.suspLevelAct n 1).app X) = 𝟙 _ := by
  have h := P.map_perm X n 1
  rw [show FinInjOmega.permHom (1 : Equiv.Perm (Fin n)) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id] at h
  rw [← cancel_epi ((P.objIso n).hom.app X), ← cancel_mono ((P.objIso n).inv.app X)]
  simp only [Category.assoc]
  exact h.symm.trans (((P.objIso n).hom_inv_id_app X).symm.trans
    (congrArg ((P.objIso n).hom.app X ≫ ·) (Category.id_comp ((P.objIso n).inv.app X)).symm))

/-- `Ωⁿ f` read along `Iⁿ` is `f` applied pointwise. -/
theorem loopEval_map (n : ℕ) : ∀ {Y Y' : SymmetricSpectrum.{u}} (f : Y ⟶ Y') (k : ℕ) (z)
    (v : Fin n → I), loopEval P.loop P.loopLevel n (Hom.app ((iterPre P.loop n).map f) k z) v =
      Hom.app f k (loopEval P.loop P.loopLevel n z v) := by
  induction n with
  | zero => intro _ _ _ _ _ _; rfl
  | succ n ih =>
    intro Y Y' f k (z : ((iterPre P.loop n).obj (P.loop.obj Y)).X k) v
    change P.loopLevel Y' k (loopEval P.loop P.loopLevel n
      (Hom.app ((iterPre P.loop n).map (P.loop.map f)) k z) (Fin.init v)) (v (Fin.last n)) = _
    rw [ih (P.loop.map f)]
    exact P.loopLevel_map f k _ _

/-- A point of `(ΩⁿY)_k` is determined by its values on `Iⁿ`. -/
theorem loopEval_injective (n : ℕ) : ∀ {Y : SymmetricSpectrum.{u}} {k : ℕ},
    Function.Injective (loopEval P.loop P.loopLevel n (Y := Y) (k := k)) := by
  induction n with
  | zero => intro _ _ z z' h; exact congrFun h Fin.elim0
  | succ n ih =>
    intro Y k z z' h
    refine ih (Y := P.loop.obj Y) (funext fun w => (P.loopLevel Y k).injective
      (Path.ext (funext fun s => ?_)))
    have e := congrFun h (Fin.snoc (α := fun _ => I) w s)
    simpa only [loopEval, Fin.init_snoc, Fin.snoc_last] using e

/-- Level `0` of `(DX)(n)` read as maps `Iⁿ → |Xₙ|`, through `(DX)(n) ≅ Ωⁿ Σ^∞|Xₙ|`. -/
noncomputable def levelZero (n : ℕ) (z : ((P.diagram.obj X).obj n).X 0) (v : Fin n → I) :
    SSet.toTop.obj (X.X n) :=
  P.suspLevelZero n X (loopEval P.loop P.loopLevel n (Hom.app ((P.objIso n).hom.app X) 0 z) v)

/-- Level `0` of `(DX)(n)` is pinned to `Ωⁿ|Xₙ|`: a point is determined by its values
`Iⁿ → |Xₙ|`. -/
theorem levelZero_injective (n : ℕ) : Function.Injective (levelZero P X n) := by
  intro z z' h
  have h' : Hom.app ((P.objIso n).hom.app X) 0 z = Hom.app ((P.objIso n).hom.app X) 0 z' :=
    P.loopEval_injective n (funext fun v => (P.suspLevelZero n X).injective (congrFun h v))
  have e := fun w => congrArg (fun g => Hom.app g 0 w) ((P.objIso n).hom_inv_id_app X)
  calc z = Hom.app ((P.objIso n).inv.app X) 0 (Hom.app ((P.objIso n).hom.app X) 0 z) := (e z).symm
    _ = Hom.app ((P.objIso n).inv.app X) 0 (Hom.app ((P.objIso n).hom.app X) 0 z') := by rw [h']
    _ = z' := e z'

/-- On level `0`, `(DX)(n)_0 ⊂ Ωⁿ|Xₙ|`, `γ ∈ Σₙ` acts by conjugation:
`(γ · z)(v) = |γ|(z(γ⁻¹ · v))` with `(γ⁻¹ · v)ᵢ = v_{γ(i)}`. -/
theorem levelZero_map_permHom (n : ℕ) (γ : Equiv.Perm (Fin n)) (z) (v : Fin n → I) :
    levelZero P X n (Hom.app ((P.diagram.obj X).map (FinInjOmega.permHom γ)) 0 z) v =
      (SSet.toTop.map (X.act n γ).hom).hom (levelZero P X n z (v ∘ γ)) := by
  unfold levelZero
  rw [P.map_perm X n γ]
  change P.suspLevelZero n X (loopEval P.loop P.loopLevel n
    (Hom.app ((P.objIso n).inv.app X ≫ (P.objIso n).hom.app X) 0
      (Hom.app ((iterPre P.loop n).map ((P.suspLevelAct n γ).app X)) 0
        (Hom.app ((P.loopAct n γ).app _) 0 (Hom.app ((P.objIso n).hom.app X) 0 z)))) v) = _
  rw [Iso.inv_hom_id_app]
  change P.suspLevelZero n X (loopEval P.loop P.loopLevel n
      (Hom.app ((iterPre P.loop n).map ((P.suspLevelAct n γ).app X)) 0
        (Hom.app ((P.loopAct n γ).app _) 0 (Hom.app ((P.objIso n).hom.app X) 0 z))) v) = _
  rw [P.loopEval_map, P.suspLevelZero_act, P.loopEval_loopAct]

/-- Degenerate case `n = 0`: `Fin 0 → I` is a point, and level `0` of `(DX)(0) ≅ Σ^∞|X₀|` is in
bijection with `|X₀|`. -/
theorem levelZero_zero_bijective : Function.Bijective fun z => levelZero P X 0 z Fin.elim0 := by
  have e := fun w => congrArg (fun g => Hom.app g 0 w) ((P.objIso 0).hom_inv_id_app X)
  have e' := fun w => congrArg (fun g => Hom.app g 0 w) ((P.objIso 0).inv_hom_id_app X)
  refine ⟨fun z z' h => ?_,
    fun y => ⟨Hom.app ((P.objIso 0).inv.app X) 0 ((P.suspLevelZero 0 X).symm y), ?_⟩⟩
  · have h' : Hom.app ((P.objIso 0).hom.app X) 0 z = Hom.app ((P.objIso 0).hom.app X) 0 z' :=
      (P.suspLevelZero 0 X).injective h
    exact (e z).symm.trans ((congrArg _ h').trans (e z'))
  · change P.suspLevelZero 0 X (Hom.app ((P.objIso 0).hom.app X) 0
      (Hom.app ((P.objIso 0).inv.app X) 0 ((P.suspLevelZero 0 X).symm y))) = y
    rw [show Hom.app ((P.objIso 0).hom.app X) 0
      (Hom.app ((P.objIso 0).inv.app X) 0 ((P.suspLevelZero 0 X).symm y)) =
        (P.suspLevelZero 0 X).symm y from e' _]
    exact (P.suspLevelZero 0 X).apply_symm_apply y

/-- Above level `0`, `Σ^∞|Xₙ|` does not collapse: if `|Xₙ|` has a point off the basepoint, so
has every level `|Xₙ| ∧ Sᵏ` (the level-0 truncation fails this). -/
theorem exists_ne_base_suspLevel (n : ℕ)
    (h : ∃ x : ((P.suspLevel n).obj X).X 0, x ≠ ((P.suspLevel n).obj X).base 0) (k : ℕ) :
    ∃ x : ((P.suspLevel n).obj X).X k, x ≠ ((P.suspLevel n).obj X).base k := by
  induction k with
  | zero => exact h
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih
    let t : OnePoint.sphere 1 := (0 : Fin 1 → ℝ)
    refine ⟨((P.suspLevel n).obj X).σ k x t, fun he => hx ?_⟩
    rw [← ((P.suspLevel n).obj X).σ_base k t] at he
    exact (P.suspLevel_σ_injective n X k _ _ t t hx (OnePoint.coe_ne_infty _) he).1

/-- Degenerate case `X = ∗`: every level of `Σ^∞|∗ₙ|` is a point. -/
theorem subsingleton_suspLevel_trivial (n k : ℕ) :
    Subsingleton (((P.suspLevel n).obj SSet.SymmetricSpectrum.trivial).X k) := by
  induction k with
  | zero =>
    have : Subsingleton (SSet.toTop.obj (SSet.SymmetricSpectrum.trivial.{u}.X n)) :=
      ShipleyDetectionSanity.subsingleton_toTop_tensorUnit
    exact (P.suspLevelZero n _).injective.subsingleton
  | succ k ih =>
    refine ⟨fun a b => ?_⟩
    obtain ⟨⟨x, t⟩, rfl⟩ := (P.isQuotientMap_suspLevel_σ n _ k).surjective a
    obtain ⟨⟨y, t'⟩, rfl⟩ := (P.isQuotientMap_suspLevel_σ n _ k).surjective b
    change ((P.suspLevel n).obj _).σ k x t = ((P.suspLevel n).obj _).σ k y t'
    rw [Subsingleton.elim x (((P.suspLevel n).obj _).base k),
      Subsingleton.elim y (((P.suspLevel n).obj _).base k), SymmetricSpectrum.σ_base,
      SymmetricSpectrum.σ_base]

/-- Degenerate case `X = ∗`, above level `0`: every level of `(D∗)(n) ≅ Ωⁿ Σ^∞|∗ₙ|` is a point. -/
theorem subsingleton_diagram_trivial (n k : ℕ) :
    Subsingleton (((P.diagram.obj SSet.SymmetricSpectrum.trivial).obj n).X k) := by
  have := P.subsingleton_suspLevel_trivial n k
  refine ⟨fun z z' => ?_⟩
  have e := fun w => congrArg (fun g => Hom.app g k w)
    ((P.objIso n).hom_inv_id_app SSet.SymmetricSpectrum.trivial)
  have h' : Hom.app ((P.objIso n).hom.app _) k z = Hom.app ((P.objIso n).hom.app _) k z' :=
    P.loopEval_injective n (funext fun _ => Subsingleton.elim _ _)
  exact (e z).symm.trans ((congrArg _ h').trans (e z'))

end SymmetricSpectrum.DetectionDiagram

namespace SymmetricSpectrum.ShipleyDetectionSanity

open Simplicial

/-- The basepoint copy of the Bousfield–Kan homotopy colimit of any `I`-diagram of levels
of spectra is nonempty: it holds the basepoint of `F(0)ₖ` paired with the vertex `id_0` of
`|B((0↓I)ᵒᵖ)|`. -/
theorem nonempty_hocolimBaseCopy (F : 𝓘 ⥤ SymmetricSpectrum.{u}) (k : ℕ) :
    (hocolimBaseCopy F k).Nonempty := by
  let j : 𝓘 := (0 : ℕ)
  let v : (nerve (Under j)ᵒᵖ) _⦋0⦌ := ComposableArrows.mk₀ (Opposite.op (Under.mk (𝟙 j)))
  let w : SSet.toTop.obj (SSet.uliftFunctor.{u, 0}.obj (nerve (Under j)ᵒᵖ)) :=
    (SSet.toTop.map ((SSet.yonedaEquiv (n := ⦋0⦌)).symm (ULift.up v))).hom
      ((SSet.toTopSimplex.{u}.inv.app ⦋0⦌).hom default)
  exact ⟨_, j, w, rfl⟩

/-- The coend insertions `F(j)ₖ × |B((j↓I)ᵒᵖ)| → hocolim_I F(−)ₖ` are jointly surjective. -/
theorem exists_hocolimIncl_eq (F : 𝓘 ⥤ SymmetricSpectrum.{u}) (k : ℕ)
    (x : TopCat.hocolim.{0, u} (F ⋙ levelTop k)) : ∃ j p, x = hocolimIncl F k j p := by
  obtain ⟨j, y, rfl⟩ := Limits.Types.jointly_surjective_of_isColimit
    (Limits.isColimitOfPreserves (forget TopCat) (Limits.colimit.isColimit _)) x
  rcases j with f | j
  · exact ⟨_, _, (congrArg (fun g => (forget TopCat).map g y)
      (Limits.colimit.w _ (Limits.WalkingMultispan.Hom.fst f))).symm⟩
  · exact ⟨j, y, rfl⟩

end SymmetricSpectrum.ShipleyDetectionSanity

namespace SymmetricSpectrum.DetectionDiagram

variable (P : DetectionDiagram.{u}) (X : SSet.SymmetricSpectrum.{u}) (H : DiagramHocolim.{u})

/-- The basepoint of level `k` of `DX` has exactly the basepoint copy of the Bousfield–Kan
homotopy colimit as its preimage under the collapse. -/
theorem collapse_eq_base_iff (k : ℕ)
    (x : TopCat.hocolim.{0, u} (P.diagram.obj X ⋙ levelTop k)) :
    (H.collapse (P.diagram.obj X) k x : ((P.detection H).obj X).X k) =
        ((P.detection H).obj X).base k ↔ x ∈ hocolimBaseCopy (P.diagram.obj X) k := by
  refine ⟨fun h => ?_, H.collapse_of_mem_baseCopy _ k x⟩
  obtain ⟨b, hb⟩ := ShipleyDetectionSanity.nonempty_hocolimBaseCopy (P.diagram.obj X) k
  rcases (H.collapse_eq_iff _ k x b).1 (h.trans (H.collapse_of_mem_baseCopy _ k b hb).symm)
    with rfl | ⟨hx, -⟩
  exacts [hb, hx]

/-- For a spectrum of spaces `Y`, the collapse onto level `k` of `DY = D(SY)` identifies no two
points off the basepoint copy. -/
theorem collapse_injective_off_baseCopy (Y : SymmetricSpectrum.{u}) (k : ℕ)
    (x y : TopCat.hocolim.{0, u} (P.diagram.obj (sing Y) ⋙ levelTop k))
    (hx : x ∉ hocolimBaseCopy (P.diagram.obj (sing Y)) k)
    (h : (H.collapse (P.diagram.obj (sing Y)) k x : ((P.detectionTop H).obj Y).X k) =
      H.collapse (P.diagram.obj (sing Y)) k y) : x = y :=
  ((H.collapse_eq_iff _ k x y).1 h).resolve_right fun h' => hx h'.1

/-- The structure map of `DX` on an insertion point: `σ(ι_j(x, w), t) = ι_j(σ(x, t), w)`, with
`σ` on the right that of `(DX)(j)`. -/
theorem detection_σ_collapse_hocolimIncl (k : ℕ) (j : 𝓘) (x : ((P.diagram.obj X).obj j).X k) (w)
    (t : OnePoint.sphere 1) :
    ((P.detection H).obj X).σ k (H.collapse (P.diagram.obj X) k (hocolimIncl _ k j (x, w))) t =
      H.collapse (P.diagram.obj X) (k + 1)
        (hocolimIncl _ (k + 1) j (((P.diagram.obj X).obj j).σ k x t, w)) :=
  H.σ_collapse_hocolimIncl _ k j x w t

/-- Degenerate case `X = ∗`: every level of `D∗` is a point (the collapsed copy of `|B(I)|`). -/
theorem subsingleton_detection_trivial (k : ℕ) :
    Subsingleton (((P.detection H).obj SSet.SymmetricSpectrum.trivial).X k) := by
  suffices h : ∀ a : ((P.detection H).obj SSet.SymmetricSpectrum.trivial).X k,
      a = ((P.detection H).obj SSet.SymmetricSpectrum.trivial).base k from
    ⟨fun a b => (h a).trans (h b).symm⟩
  intro a
  obtain ⟨x, rfl⟩ := @Topology.IsQuotientMap.surjective _ _
    (TopologicalSpace.compactlyGenerated _) _ _ (H.isQuotientMap_collapse _ k) a
  obtain ⟨j, ⟨y, w⟩, rfl⟩ := ShipleyDetectionSanity.exists_hocolimIncl_eq _ k x
  have := P.subsingleton_diagram_trivial j k
  exact H.collapse_of_mem_baseCopy _ k _
    ⟨j, w, by rw [Subsingleton.elim y (((P.diagram.obj _).obj j).base k)]⟩

/-- `D` on maps of spectra of spaces: `(D f)(ι_j(x, w)) = ι_j((D(Sf))_j(x), w)`. -/
theorem app_map_detectionTop_collapse_hocolimIncl {Y Y' : SymmetricSpectrum.{u}} (f : Y ⟶ Y')
    (k : ℕ) (j : 𝓘) (x : ((P.diagram.obj (sing Y)).obj j).X k) (w) :
    Hom.app ((P.detectionTop H).map f) k
        (H.collapse (P.diagram.obj (sing Y)) k (hocolimIncl _ k j (x, w))) =
      H.collapse (P.diagram.obj (sing Y')) k
        (hocolimIncl _ k j (Hom.app ((P.diagram.map (singFunctor.map f)).app j) k x, w)) :=
  H.app_map_collapse_hocolimIncl (P.diagram.map (singFunctor.map f)) k j x w

end SymmetricSpectrum.DetectionDiagram


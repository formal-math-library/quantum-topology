import Canon.AlgebraicTopology.ModelCategory.Rectification
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic

universe w v u

open CategoryTheory Limits MonoidalCategory Opposite HomotopicalAlgebra

namespace HomotopicalAlgebra.RectificationSanity

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [SymmetricCategory A]
  [ModelCategory A]

/-- A map of `A`, viewed as an equivariant map between trivial `Σₙ`-objects. -/
def trivialActionMap (n : ℕ) {E B : A} (p : E ⟶ B) :
    Action.trivial (Equiv.Perm (Fin n)) E ⟶ Action.trivial (Equiv.Perm (Fin n)) B where
  hom := p
  comm _ := (Category.id_comp p).trans (Category.comp_id p).symm

/-- `n = 0`: if some map is a power cofibration then the unit `𝟙_ A` is cofibrant
(`∧⁰(f) = (∅ ⟶ 𝟙_)` must be a cofibration). -/
theorem isCofibrant_unit_of_isPowerCofibration {X Y : A} {f : X ⟶ Y}
    (hf : IsPowerCofibration f) : IsCofibrant (𝟙_ A) := by
  show Cofibration _
  rw [cofibration_iff, ← trivialFibrations_llp]
  intro E B p hp
  refine ⟨fun {t b} sq => ?_⟩
  have hu : ∀ w : List Bool, w.length = 0 ∧ false ∈ w → False := by
    rintro (_ | ⟨a, w⟩) ⟨h₁, h₂⟩ <;> simp_all
  obtain ⟨l, -, -, hl⟩ := hf 0 (trivialActionMap 0 p) hp (fun w h => (hu w h).elim)
    (fun w h => match w, h with
      | [], _ => b
      | _ :: _, h => absurd h.1 (by simp))
    (fun w _ h _ => (hu w h).elim) (fun _ _ hk => absurd hk (Nat.not_lt_zero _))
    (fun _ _ hk => absurd hk (Nat.not_lt_zero _)) (fun w _ h _ => (hu w h).elim)
  exact ⟨⟨{ l := l [] ⟨rfl, by simp⟩
            fac_left := initial.hom_ext _ _
            fac_right := hl [] _ }⟩⟩

/-- `n = 1`: a power cofibration is a cofibration (`∧¹(f) ≅ f` and `Σ₁` is trivial). -/
theorem cofibration_of_isPowerCofibration {X Y : A} {f : X ⟶ Y}
    (hf : IsPowerCofibration f) : cofibrations A f := by
  rw [← trivialFibrations_llp]
  intro E B p hp
  refine ⟨fun {t b} sq => ?_⟩
  have key : ∀ w : List Bool, w.length = 1 ∧ false ∈ w → w = [false] := by
    rintro (_ | ⟨a, _ | ⟨c, w⟩⟩) ⟨h₁, h₂⟩ <;> simp_all
  have key' : ∀ w : List Bool, w.length = 1 ∧ false ∉ w → w = [true] := by
    rintro (_ | ⟨a, _ | ⟨c, w⟩⟩) ⟨h₁, h₂⟩ <;> simp_all
  let u : ∀ w : List Bool, w.length = 1 ∧ false ∈ w → (cubeVertex X Y w ⟶ E) :=
    fun w h => eqToHom (congrArg (cubeVertex X Y) (key w h)) ≫ (ρ_ X).hom ≫ t
  let v : ∀ w : List Bool, w.length = 1 ∧ false ∉ w → (cubeVertex X Y w ⟶ B) :=
    fun w h => eqToHom (congrArg (cubeVertex X Y) (key' w h)) ≫ (ρ_ Y).hom ≫ b
  have hT : [true].length = 1 ∧ false ∉ [true] := ⟨rfl, by simp⟩
  have hF : [false].length = 1 ∧ false ∈ [false] := ⟨rfl, by simp⟩
  obtain ⟨l, -, hl₁, hl₂⟩ := hf 1 (trivialActionMap 1 p) hp u v
    (by
      intro w k h h'
      obtain rfl := key w h
      rcases k with _ | _ | k
      · exact absurd h'.2 (by simp [cubeFlipIndex])
      · exact (Category.id_comp _).symm.trans (congrArg
          (fun g : X ⊗ 𝟙_ A ⟶ X ⊗ 𝟙_ A => g ≫ u [false] h) (whiskerLeft_id X (𝟙_ A)).symm)
      · exact (Category.id_comp _).symm.trans (congrArg
          (fun g : X ⊗ 𝟙_ A ⟶ X ⊗ 𝟙_ A => g ≫ u [false] h) (whiskerLeft_id X (𝟙_ A)).symm))
    (fun _ _ hk => absurd hk (by omega)) (fun _ _ hk => absurd hk (by omega))
    (by
      intro w k h h'
      obtain rfl := key w h
      rcases k with _ | k
      · change (𝟙 _ ≫ (ρ_ X).hom ≫ t) ≫ p = (f ▷ 𝟙_ A) ≫ 𝟙 _ ≫ (ρ_ Y).hom ≫ b
        rw [Category.id_comp, Category.id_comp, Category.assoc, sq.w,
          rightUnitor_naturality_assoc]
      · exact absurd h'.2 (by simp [cubeFlipIndex]))
  have h₁ : (f ▷ 𝟙_ A) ≫ l [true] hT = u [false] hF := hl₁ [false] 0 hF hT
  refine ⟨⟨{ l := (ρ_ Y).inv ≫ l [true] hT, fac_left := ?_, fac_right := ?_ }⟩⟩
  · have h₃ : (ρ_ X).inv ≫ u [false] hF = t := by
      change (ρ_ X).inv ≫ 𝟙 _ ≫ (ρ_ X).hom ≫ t = t
      simp
    exact (rightUnitor_inv_naturality_assoc f (l [true] hT)).trans
      ((congrArg ((ρ_ X).inv ≫ ·) h₁).trans h₃)
  · have h₂ : l [true] hT ≫ p = v [true] hT := hl₂ [true] hT
    calc ((ρ_ Y).inv ≫ l [true] hT) ≫ p = (ρ_ Y).inv ≫ l [true] hT ≫ p := Category.assoc _ _ _
      _ = (ρ_ Y).inv ≫ v [true] hT := congrArg ((ρ_ Y).inv ≫ ·) h₂
      _ = b := by
          change (ρ_ Y).inv ≫ 𝟙 _ ≫ (ρ_ Y).hom ≫ b = b
          simp

/-- A power cofibrant object is cofibrant. -/
theorem isCofibrant_of_isPowerCofibrant {X : A} (h : IsPowerCofibrant X) : IsCofibrant X :=
  (cofibration_iff _).2 (cofibration_of_isPowerCofibration h)

/-- If some object is power cofibrant then the unit is cofibrant. -/
theorem isCofibrant_unit_of_isPowerCofibrant {X : A} (h : IsPowerCofibrant X) :
    IsCofibrant (𝟙_ A) :=
  isCofibrant_unit_of_isPowerCofibration h

/-- In a freely powered `A`, every cofibrant object is power cofibrant. -/
theorem isPowerCofibrant_of_isCofibrant (hA : IsFreelyPowered.{w} A) {X : A}
    (hX : IsCofibrant X) : IsPowerCofibrant X :=
  hA.isPowerCofibration _ ((cofibration_iff _).1 hX)

/-- In a freely powered `A`, `Z ◁ f` is a weak equivalence for every trivial cofibration `f`. -/
theorem weakEquivalence_whiskerLeft (hA : IsFreelyPowered.{w} A) (Z : A) {X Y : A}
    (f : X ⟶ Y) (hf : trivialCofibrations A f) : weakEquivalences A (Z ◁ f) :=
  hA.monoidAxiom _ ((le_sInf fun _ hW => hW.1 :
    _ ≤ MorphismProperty.weakSaturation.{w} _) _ (MorphismProperty.ofHoms.mk
      (⟨Z, ⟨Arrow.mk f, hf⟩⟩ : Σ _ : A, {g : Arrow A // trivialCofibrations A g.hom})))

/-- In a freely powered `A`, an object is power cofibrant iff it is cofibrant (replaces the
hocolim condition of HA Lemma 4.5.4.11(2), which needs the `Σₙ`-object `Y^{⊗n}`). -/
theorem isPowerCofibrant_iff_isCofibrant (hA : IsFreelyPowered.{w} A) (X : A) :
    IsPowerCofibrant X ↔ IsCofibrant X :=
  ⟨isCofibrant_of_isPowerCofibrant, isPowerCofibrant_of_isCofibrant hA⟩

/-- In a freely powered `A`, the unit is power cofibrant. -/
theorem isPowerCofibrant_unit (hA : IsFreelyPowered.{w} A) : IsPowerCofibrant (𝟙_ A) :=
  isPowerCofibrant_of_isCofibrant hA hA.isCofibrant_unit

end HomotopicalAlgebra.RectificationSanity

namespace CategoryTheory.RectificationSanity

/-- The unit algebra is proper (the unit object is self-dual). -/
theorem isProper_trivial (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    (Mon.trivial C).IsProper :=
  ⟨𝟙_ C, ⟨exactPairingUnit⟩⟩

/-- The monoid `ℕ`, as an algebra in `(Type, ×)`, is not proper: a dualizable object of
`(Type, ×)` is a subsingleton. -/
theorem not_isProper_nat :
    ¬ (MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)).IsProper := by
  rintro ⟨D, ⟨P⟩⟩
  have e : ∀ n : ℕ, (P.coevaluation' PUnit.unit : ℕ × D).1 = n := fun n => by
    have hn := ConcreteCategory.congr_hom P.evaluation_coevaluation'
      ((PUnit.unit, n) : PUnit.{1} × ℕ)
    exact congrArg (@_root_.Prod.fst ℕ PUnit.{1}) hn
  exact Nat.zero_ne_one ((e 0).symm.trans (e 1))

open CartesianMonoidalCategory Simplicial

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [SimplicialCategory C] (F : SimplicialCategory.Cotensoring C)

/-- The cotensor of an algebra has as underlying object the cotensor of the underlying object. -/
theorem cotensor_forget (K : SSet.{v}ᵒᵖ) :
    Nonempty ((CommMon.cotensor F).obj K ⋙ CommMon.forget C ≅
      CommMon.forget C ⋙ F.cotensor.obj K) :=
  ⟨NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)⟩

/-- `R^{Δ⁰} ≅ R` as commutative algebras, naturally in `R`. -/
theorem nonempty_cotensor_stdSimplex_zero_iso :
    Nonempty ((CommMon.cotensor F).obj (op Δ[0]) ≅ 𝟭 (CommMon C)) :=
  ⟨(CommMon.cotensor F).mapIso
      (Iso.op { hom := toUnit Δ[0], inv := SSet.stdSimplex.isTerminalObj₀.from _
                hom_inv_id := SSet.stdSimplex.ext₀, inv_hom_id := toUnit_unique _ _ }).symm ≪≫
    CommMon.cotensorUnitIso F⟩

/-- The forgetful functor `CAlg(C) ⥤ C` on mapping spaces, `x ↦ homEquiv x`, is natural in `[n]`:
it is a map of simplicial sets `Map_{CAlg}(R, S) ⟶ Map_C(R, S)`. -/
theorem homEquiv_simplicialHom_map (R S : CommMon C) {m n : SimplexCategory} (θ : m ⟶ n)
    (x : (CommMon.simplicialHom F R S).obj (op n)) :
    SSet.yonedaEquiv (F.homEquiv Δ[m.len] R.X S.X
        ((CommMon.simplicialHom F R S).map θ.op x).hom.hom) =
      (SimplicialCategory.sHom R.X S.X).map θ.op
        (SSet.yonedaEquiv (F.homEquiv Δ[n.len] R.X S.X x.hom.hom)) := by
  rw [SSet.yonedaEquiv_naturality]
  exact congrArg SSet.yonedaEquiv (F.homEquiv_comp_cotensor (SSet.stdSimplex.map θ) x.hom.hom)

/-- The forgetful map on mapping spaces preserves identities: the constant map `R ⟶ R^K` goes to
the constant map `K ⟶ Map(R, R)` at the identity (this tests `homEquiv_unit`). -/
theorem homEquiv_cotensorUnit (K : SSet.{v}) (R : CommMon C) :
    F.homEquiv K R.X R.X ((CommMon.cotensorUnit F K).app R).hom.hom =
      toUnit K ≫ eId SSet.{v} R.X := by
  have hu : ((CommMon.cotensorUnit F K).app R).hom.hom =
      F.unitIso.inv.app R.X ≫ (F.cotensor.map (toUnit K).op).app R.X := by
    rw [CommMon.cotensorUnit, NatTrans.comp_app, CommMon.comp_hom,
      CommMon.cotensorUnitIso_inv_app_hom, CommMon.cotensor_map_app_hom]
    rfl
  rw [hu, F.homEquiv_comp_cotensor, F.homEquiv_unit, Iso.inv_hom_id_app]
  exact congrArg (toUnit K ≫ ·) (eHomEquiv_id SSet.{v} R.X)

omit [MonoidalCategory C] [BraidedCategory C] in
/-- Whiskering the first factor by `g` and composing is composing with `g` whiskered into the
second factor (associativity of enriched composition, helper). -/
theorem eHomWhiskerLeft_whiskerRight_eComp (X : C) {Y Y' : C} (g : Y ⟶ Y') (Z : C) :
    eHomWhiskerLeft SSet.{v} X g ▷ _ ≫ eComp SSet.{v} X Y' Z =
      _ ◁ eHomWhiskerRight SSet.{v} g Z ≫ eComp SSet.{v} X Y Z := by
  simp only [eHomWhiskerLeft, eHomWhiskerRight, comp_whiskerRight, Category.assoc,
    MonoidalCategory.whiskerLeft_comp]
  rw [← e_assoc', associator_naturality_middle_assoc, triangle_assoc_comp_right_inv_assoc]

/-- In `C`, the composite `f ≫ g^K ≫ (Y^K)^K ≅ Y^{K × K} ⟶ Y^K` (restriction along the
diagonal) corresponds under `homEquiv` to the enriched composite of the maps `K ⟶ Map(−, −)` of
`f` and `g` (this tests `homEquiv_prodIso`). -/
theorem homEquiv_comp_map_prodIso (K : SSet.{v}) {X Y Z : C}
    (f : X ⟶ (F.cotensor.obj (op K)).obj Y) (g : Y ⟶ (F.cotensor.obj (op K)).obj Z) :
    F.homEquiv K X Z (f ≫ (F.cotensor.obj (op K)).map g ≫ (F.prodIso K K).hom.app Z ≫
        (F.cotensor.map (lift (𝟙 K) (𝟙 K)).op).app Z) =
      lift (F.homEquiv K X Y f) (F.homEquiv K Y Z g) ≫ SimplicialCategory.sHomComp X Y Z := by
  rw [← Category.assoc, ← Category.assoc, F.homEquiv_comp_cotensor, F.homEquiv_prodIso,
    F.homEquiv_comp_right, Category.assoc, cotensorComparison,
    ← MonoidalClosed.curry_natural_left, BraidedCategory.braiding_naturality_right_assoc,
    ← whisker_exchange_assoc, eHomWhiskerLeft_whiskerRight_eComp, ← whiskerLeft_comp_assoc,
    ← F.homEquiv_comp_left, Category.comp_id, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry]
  simp only [SimplicialCategory.sHomComp, lift_whiskerLeft_assoc, Category.id_comp,
    lift_braiding_hom_assoc]

/-- The forgetful map on mapping spaces preserves composition: the `K`-parametrised Kleisli
composite `x ≫ y^K ≫ (diagonal)` of `CAlg(C)` goes to the enriched composite in `C` of the
images (at `K = Δ[n]` this is the levelwise composition of `Map(−, −)`). -/
theorem homEquiv_kleisli (K : SSet.{v}) {R S U : CommMon C}
    (x : R ⟶ ((CommMon.cotensor F).obj (op K)).obj S)
    (y : S ⟶ ((CommMon.cotensor F).obj (op K)).obj U) :
    F.homEquiv K R.X U.X (x ≫ ((CommMon.cotensor F).obj (op K)).map y ≫
        (CommMon.cotensorMul F K).app U).hom.hom =
      lift (F.homEquiv K R.X S.X x.hom.hom) (F.homEquiv K S.X U.X y.hom.hom) ≫
        SimplicialCategory.sHomComp R.X S.X U.X := by
  simp only [CommMon.comp_hom, CommMon.cotensor_obj_map_hom, CommMon.cotensorMul_app_hom]
  exact homEquiv_comp_map_prodIso F K x.hom.hom y.hom.hom

/-- Each `Y^K` of a cotensoring is an enriched cotensor in the sense of Canon's
`EnrichedCotensor` (`Canon.CategoryTheory.Enriched.Tensored`), whose counit induces the
cotensor adjunction `homEquiv`. -/
theorem exists_enrichedCotensor (K : SSet.{v}) (Y : C) :
    ∃ P : EnrichedCotensor SSet.{v} K Y, ∃ h : P.obj = (F.cotensor.obj (op K)).obj Y,
      ∀ {X : C} (g : X ⟶ (F.cotensor.obj (op K)).obj Y),
        F.homEquiv K X Y g = P.counit ≫ eHomWhiskerRight SSet.{v} (g ≫ eqToHom h.symm) Y := by
  refine ⟨⟨_, F.homEquiv K _ Y (𝟙 _), F.isIso_cotensorComparison K Y⟩, rfl, fun g => ?_⟩
  rw [eqToHom_refl, Category.comp_id, ← F.homEquiv_comp_left, Category.comp_id]

end CategoryTheory.RectificationSanity

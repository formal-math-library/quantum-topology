import Canon.AlgebraicTopology.TQFT.Defect.Functor
import Canon.Topology.ThreeManifold.Shadow.Basic

open Set CategoryTheory MonoidalCategory Limits

noncomputable section

namespace DefectFunctorSanity

/-- `0`-dimensional defect data with label set `Bool`. -/
def boolData : DefectData.{0} 0 := (⟨Bool, ⟨true⟩⟩ : {L : Type // Nonempty L})

/-- `0`-dimensional defect data with one label. -/
def unitData : DefectData.{0} 0 := (⟨PUnit, ⟨PUnit.unit⟩⟩ : {L : Type // Nonempty L})

/-- The constant morphism `unitData → boolData` with value `b`. -/
def constHom (b : Bool) : unitData ⟶ boolData :=
  ⟨fun j => match j with
    | 0 => fun _ => b
    | _ + 1 => fun x => x, trivial⟩

/-- The unique morphism to `unitData`. -/
def toUnitData (D : DefectData.{0} 0) : D ⟶ unitData :=
  ⟨fun j => match j with
    | 0 => fun _ => PUnit.unit
    | _ + 1 => fun x => x, trivial⟩

/-- Every label map of `0`-dimensional defect data is a morphism (no adjacency maps). -/
theorem isHom_zero (D D' : DefectData.{0} 0) (h : ∀ j, D.labels j → D'.labels j) :
    DefectData.IsHom D D' h := trivial

/-- Two constant maps to `Bool` do not exhibit `PUnit` as `Bool ⊗ Bool`. -/
theorem not_isTensorProduct_unitData :
    ¬ DefectData.IsTensorProduct (BinaryFan.mk (constHom true) (constHom true)) := by
  rintro ⟨hl⟩
  obtain ⟨l, hl1, -⟩ := BinaryFan.IsLimit.lift' hl (𝟙 boolData) (𝟙 boolData)
  have h2 : (true : Bool) = false := congrArg (fun m : boolData ⟶ boolData => m.1 0 false) hl1
  exact Bool.noConfusion h2

/-- The one-label datum is the unit `D^id` of `0`-dimensional defect data. -/
theorem isTensorUnit_unitData : unitData.IsTensorUnit :=
  ⟨IsTerminal.ofUniqueHom toUnitData fun D m => Subtype.ext <| funext fun j => funext fun x => by
    cases j with
    | zero => rfl
    | succ j => exact (x : PEmpty).elim⟩

/-- `Bool`-labelled data are not a unit: two different morphisms from `unitData`. -/
theorem not_isTensorUnit_boolData : ¬ boolData.IsTensorUnit := by
  rintro ⟨h⟩
  have h2 : (true : Bool) = false :=
    congrArg (fun m : unitData ⟶ boolData => m.1 0 PUnit.unit)
      (h.hom_ext (constHom true) (constHom false))
  exact Bool.noConfusion h2

/-- Relabelling the `0`-sphere `(a, b)` along `h` gives `(h a, h b)`. -/
theorem relabel_orientedSphereZero {L L' : ℕ → Type} (h : ∀ j, L j → L' j) (a b : L 0) :
    (orientedSphereZero a b).relabel h = orientedSphereZero (h 0 a) (h 0 b) := by
  unfold OrientedStratification.relabel orientedSphereZero
  congr 1
  funext y
  dsimp only
  by_cases hc : 0 < y 0
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc]

/-- A morphism of `1`-dimensional defect data commutes with the source maps:
`s'(h₀x) = h₁(s x)`. -/
theorem source_hom {D D' : DefectData.{0} 1} (h : D ⟶ D') (x : D.labels 0) :
    D'.source (h.1 0 x) = h.1 1 (D.source x) := by
  have hS := h.2.2 x 1 (orientedSphereZero (D.adjacencyMap x 1).1 (D.adjacencyMap x 1).2) rfl
  replace hS := (relabel_orientedSphereZero _ _ _).symm.trans hS
  have := congrArg (fun S : OrientedStratification _ _ _ => S.label (fun _ => -1)) hS
  norm_num [orientedSphereZero] at this
  exact (eq_of_heq (Sigma.mk.inj_iff.mp this).2).symm

/-- A morphism of `1`-dimensional defect data commutes with the target maps. -/
theorem target_hom {D D' : DefectData.{0} 1} (h : D ⟶ D') (x : D.labels 0) :
    D'.target (h.1 0 x) = h.1 1 (D.target x) := by
  have hS := h.2.2 x 1 (orientedSphereZero (D.adjacencyMap x 1).1 (D.adjacencyMap x 1).2) rfl
  replace hS := (relabel_orientedSphereZero _ _ _).symm.trans hS
  have := congrArg (fun S : OrientedStratification _ _ _ => S.label (fun _ => 1)) hS
  norm_num [orientedSphereZero] at this
  exact (eq_of_heq (Sigma.mk.inj_iff.mp this).2).symm

/-- `1`-dimensional data: line labels `Bool`, one point label with `f₀ ≡ (true, true)`. -/
def boolLineData : DefectData.{0} 1 :=
  (⟨boolData, PUnit, ⟨fun _ _ => (true, true), fun _ => rfl⟩⟩ : (defectLevel 0).NextData)

/-- The label family: identity on points, `not` on lines. -/
def flipLabels : ∀ j, boolLineData.labels j → boolLineData.labels j
  | 0 => id
  | 1 => (Bool.not : Bool → Bool)
  | _ + 2 => id

/-- Flipping the line labels while keeping the point is not a morphism
(`s'(h₀x) ≠ h₁(s x)`). -/
theorem not_isHom_flip : ¬ DefectData.IsHom boolLineData boolLineData flipLabels := by
  intro hh
  have := source_hom ⟨flipLabels, hh⟩ PUnit.unit
  exact Bool.noConfusion this

/-- `1`-dimensional data with one line label and one point label, `f₀ ≡ (unit, unit)`. -/
def idData : DefectData.{0} 1 :=
  (⟨(⟨PUnit, ⟨PUnit.unit⟩⟩ : {L : Type // Nonempty L}), PUnit,
    ⟨fun _ _ => (PUnit.unit, PUnit.unit), fun _ => rfl⟩⟩ : (defectLevel 0).NextData)

/-- The unique morphism to `idData`. -/
def toIdData (E : DefectData.{0} 1) : E ⟶ idData :=
  ⟨fun j => match j with
    | 0 => fun _ => PUnit.unit
    | 1 => fun _ => PUnit.unit
    | _ + 2 => fun x => x, ⟨trivial, fun x ε S hS => by
      change S = _ at hS
      subst hS
      exact relabel_orientedSphereZero _ _ _⟩⟩

/-- `idData` is the unit `D^id` of `1`-dimensional defect data. -/
theorem isTensorUnit_idData : idData.IsTensorUnit :=
  ⟨IsTerminal.ofUniqueHom toIdData fun E m => Subtype.ext <| funext fun j => funext fun x => by
    match j, x with
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, x => exact (x : PEmpty).elim⟩

/-- `0`-dimensional data with labels `Bool × Bool`. -/
def prodData : DefectData.{0} 0 := (⟨Bool × Bool, ⟨(true, true)⟩⟩ : {L : Type // Nonempty L})

/-- The first projection `prodData → boolData`. -/
def fstHom : prodData ⟶ boolData :=
  ⟨fun j => match j with
    | 0 => Prod.fst
    | _ + 1 => fun x => x, trivial⟩

/-- The second projection `prodData → boolData`. -/
def sndHom : prodData ⟶ boolData :=
  ⟨fun j => match j with
    | 0 => Prod.snd
    | _ + 1 => fun x => x, trivial⟩

/-- `Bool × Bool` with its projections is `Bool ⊗ Bool` in `D⁰`. -/
theorem isTensorProduct_prodData : DefectData.IsTensorProduct (BinaryFan.mk fstHom sndHom) :=
  ⟨BinaryFan.IsLimit.mk _
    (fun f g => ⟨fun j => match j with
      | 0 => fun x => (f.1 0 x, g.1 0 x)
      | _ + 1 => fun x => x, trivial⟩)
    (fun f g => Subtype.ext <| funext fun j => funext fun x => by
      match j, x with
      | 0, _ => rfl
      | _ + 1, x => exact (x : PEmpty).elim)
    (fun f g => Subtype.ext <| funext fun j => funext fun x => by
      match j, x with
      | 0, _ => rfl
      | _ + 1, x => exact (x : PEmpty).elim)
    (fun f g m h₁ h₂ => Subtype.ext <| funext fun j => funext fun x => by
      match j, x with
      | 0, x =>
        exact Prod.ext (congrFun (congrFun (congrArg Subtype.val h₁) 0) x)
          (congrFun (congrFun (congrArg Subtype.val h₂) 0) x)
      | _ + 1, x => exact (x : PEmpty).elim)⟩

/-- The bordism categories of a family are symmetric: `β_{Y,X} ∘ β_{X,Y} = id`. -/
theorem braiding_symm {n : ℕ} (B : DefectBordismFamily.{0, 0, 0} n) (D : DefectData (n + 1))
    (X Y : B.Bord D) : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ :=
  SymmetricCategory.symmetry X Y

/-- A defect TQFT sends the unit (the empty manifold) to `k`. -/
theorem unit_iso {n : ℕ} {B : DefectBordismFamily.{0, 0, 0} n} (Z : DefectTQFT B ℚ) :
    Nonempty (Z.toFunctor.obj (𝟙_ _) ≅ 𝟙_ (ModuleCat.{0} ℚ)) :=
  ⟨(Functor.Monoidal.εIso Z.toFunctor).symm⟩

/-- A defect TQFT maps the symmetry to the symmetry: `Z(β) = μ ∘ β ∘ μ⁻¹`. -/
theorem map_braiding {n : ℕ} {B : DefectBordismFamily.{0, 0, 0} n} (Z : DefectTQFT B ℚ)
    (X Y : B.Bord Z.data) : Z.toFunctor.map (β_ X Y).hom =
      (Functor.Monoidal.μIso Z.toFunctor X Y).inv ≫ (β_ _ _).hom ≫
        Functor.LaxMonoidal.μ Z.toFunctor Y X := by
  rw [← Z.isBraided X Y, Functor.Monoidal.μIso_inv, Functor.Monoidal.δ_μ_assoc]

/-- A morphism `Z → Z'` has components `Z(Y) → Z'(h_* Y)`. -/
theorem hom_app {n : ℕ} {B : DefectBordismFamily.{0, 0, 0} n} {Z Z' : DefectTQFT B ℚ} (m : Z ⟶ Z')
    (Y : B.Bord Z.data) : ∃ f : Z.toFunctor.obj Y ⟶ Z'.toFunctor.obj ((B.map m.base).obj Y),
      f = m.fiber.app Y := ⟨_, rfl⟩

/-- The composite of morphisms has the composite map of defect data. -/
theorem comp_base {n : ℕ} {B : DefectBordismFamily.{0, 0, 0} n} {Z Z' Z'' : DefectTQFT B ℚ}
    (f : Z ⟶ Z') (g : Z' ⟶ Z'') : (f ≫ g).base = f.base ≫ g.base := rfl

/-- `P(M) = (p₁(M), p₂(M))`. -/
theorem projection_obj {n : ℕ} (B : DefectBordismFamily.{0, 0, 0} n) {D D' : DefectData (n + 1)}
    (c : BinaryFan D D') (hc : DefectData.IsTensorProduct c) (M : B.Bord c.pt) :
    (B.projection c hc).obj M = ((B.map c.fst).obj M, (B.map c.snd).obj M) := rfl

/-- `P(f) = (p₁ f, p₂ f)` on bordisms. -/
theorem projection_map {n : ℕ} (B : DefectBordismFamily.{0, 0, 0} n) {D D' : DefectData (n + 1)}
    (c : BinaryFan D D') (hc : DefectData.IsTensorProduct c) {M N : B.Bord c.pt} (f : M ⟶ N) :
    (B.projection c hc).map f = ((B.map c.fst).map f, (B.map c.snd).map f) := rfl

/-- The first component of `P` is `p₁ = (c.fst)_*`. -/
theorem projection_comp_fst {n : ℕ} (B : DefectBordismFamily.{0, 0, 0} n)
    {D D' : DefectData (n + 1)} (c : BinaryFan D D') (hc : DefectData.IsTensorProduct c) :
    B.projection c hc ⋙ CategoryTheory.Prod.fst _ _ = B.map c.fst := rfl

/-- The multiplication of `P` has components the multiplications of `(c.fst)_*` and `(c.snd)_*`. -/
theorem projection_μ {n : ℕ} (B : DefectBordismFamily.{0, 0, 0} n) {D D' : DefectData (n + 1)}
    (c : BinaryFan D D') (hc : DefectData.IsTensorProduct c) (X Y : B.Bord c.pt) :
    letI : (B.map (D' := D) c.fst).Monoidal := (B.braided _).toMonoidal
    letI : (B.map (D' := D') c.snd).Monoidal := (B.braided _).toMonoidal
    (Functor.LaxMonoidal.μ (B.projection c hc) X Y).1 =
        Functor.LaxMonoidal.μ (B.map (D' := D) c.fst) X Y ∧
      (Functor.LaxMonoidal.μ (B.projection c hc) X Y).2 =
        Functor.LaxMonoidal.μ (B.map (D' := D') c.snd) X Y := by
  let _ : (B.map (D' := D) c.fst).Monoidal := (B.braided _).toMonoidal
  let _ : (B.map (D' := D') c.snd).Monoidal := (B.braided _).toMonoidal
  exact ⟨Functor.prod'_μ_fst _ _ X Y, Functor.prod'_μ_snd _ _ X Y⟩

/-- The unit of `P` has components the units of `(c.fst)_*` and `(c.snd)_*`. -/
theorem projection_ε {n : ℕ} (B : DefectBordismFamily.{0, 0, 0} n) {D D' : DefectData (n + 1)}
    (c : BinaryFan D D') (hc : DefectData.IsTensorProduct c) :
    letI : (B.map (D' := D) c.fst).Monoidal := (B.braided _).toMonoidal
    letI : (B.map (D' := D') c.snd).Monoidal := (B.braided _).toMonoidal
    (Functor.LaxMonoidal.ε (B.projection c hc)).1 =
        Functor.LaxMonoidal.ε (B.map (D' := D) c.fst) ∧
      (Functor.LaxMonoidal.ε (B.projection c hc)).2 =
        Functor.LaxMonoidal.ε (B.map (D' := D') c.snd) := by
  let _ : (B.map (D' := D) c.fst).Monoidal := (B.braided _).toMonoidal
  let _ : (B.map (D' := D') c.snd).Monoidal := (B.braided _).toMonoidal
  exact ⟨Functor.prod'_ε_fst _ _, Functor.prod'_ε_snd _ _⟩

/-- `P` is symmetric in its first component: `p₁(β_{X,Y}) ∘ μ = μ ∘ β_{p₁ X, p₁ Y}`. -/
theorem projection_braided_fst {n : ℕ} (B : DefectBordismFamily.{0, 0, 0} n)
    {D D' : DefectData (n + 1)} (c : BinaryFan D D') (hc : DefectData.IsTensorProduct c)
    (X Y : B.Bord c.pt) :
    (Functor.LaxMonoidal.μ (B.projection c hc) X Y ≫ (B.projection c hc).map (β_ X Y).hom).1 =
      (β_ _ _).hom ≫ (Functor.LaxMonoidal.μ (B.projection c hc) Y X).1 := by
  let _ : (B.map (D' := D) c.fst).Monoidal := (B.braided _).toMonoidal
  let _ : (B.map (D' := D') c.snd).Monoidal := (B.braided _).toMonoidal
  dsimp only [DefectBordismFamily.projection, DefectBordismFamily.pairingAlongFan,
    DefectBordismFamily.instMonoidalProjection]
  rw [prod_comp_fst, Functor.prod'_μ_fst, Functor.prod'_μ_fst]
  simp only [Functor.prod'_map]
  exact Functor.LaxBraided.braided (self := (B.braided c.fst).toLaxBraided) X Y

/-- `P` is symmetric in its second component: `p₂(β_{X,Y}) ∘ μ = μ ∘ β_{p₂ X, p₂ Y}`. -/
theorem projection_braided_snd {n : ℕ} (B : DefectBordismFamily.{0, 0, 0} n)
    {D D' : DefectData (n + 1)} (c : BinaryFan D D') (hc : DefectData.IsTensorProduct c)
    (X Y : B.Bord c.pt) :
    (Functor.LaxMonoidal.μ (B.projection c hc) X Y ≫ (B.projection c hc).map (β_ X Y).hom).2 =
      (β_ _ _).hom ≫ (Functor.LaxMonoidal.μ (B.projection c hc) Y X).2 := by
  let _ : (B.map (D' := D) c.fst).Monoidal := (B.braided _).toMonoidal
  let _ : (B.map (D' := D') c.snd).Monoidal := (B.braided _).toMonoidal
  dsimp only [DefectBordismFamily.projection, DefectBordismFamily.pairingAlongFan,
    DefectBordismFamily.instMonoidalProjection]
  rw [prod_comp_snd, Functor.prod'_μ_snd, Functor.prod'_μ_snd]
  simp only [Functor.prod'_map]
  exact Functor.LaxBraided.braided (self := (B.braided c.snd).toLaxBraided) X Y

/-- On the diagonal fan `(D, 𝟙, 𝟙)`, the pairing along the fan is the diagonal: `M ↦ (M, M)`
(`(id_D)_*` is the identity on objects), not the print's `P`. -/
theorem projection_diag_obj {n : ℕ} (B : DefectBordismFamily.{0, 0, 0} n)
    (D : DefectData (n + 1)) (M : B.Bord D) :
    (B.pairingAlongFan (BinaryFan.mk (𝟙 D) (𝟙 D))).obj M = (M, M) := by
  obtain ⟨e, -⟩ := B.mapId_app D M
  exact Prod.ext e e

/-- `P` is symmetric: `μ_{X,Y} ≫ P(β_{X,Y}) = β_{P X, P Y} ≫ μ_{Y,X}` for the componentwise
braiding on `Bord D × Bord D'`. -/
theorem projection_isBraidedMonoidal {n : ℕ} (B : DefectBordismFamily.{0, 0, 0} n)
    {D D' : DefectData (n + 1)} (c : BinaryFan D D') (hc : DefectData.IsTensorProduct c) :
    letI := DefectBordismFamily.braidedCategoryProd (C := B.Bord D) (C' := B.Bord D')
    (B.projection c hc).IsBraidedMonoidal := by
  intro X Y
  exact Prod.ext (projection_braided_fst B c hc X Y) (projection_braided_snd B c hc X Y)

/-- The componentwise braiding of `Vect_ℚ × Vect_ℚ`: its components are the braidings of the
factors. -/
theorem braidedCategoryProd_braiding (X Y : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) :
    letI := DefectBordismFamily.braidedCategoryProd (C := ModuleCat.{0} ℚ)
      (C' := ModuleCat.{0} ℚ)
    (β_ X Y).hom = ((β_ X.1 Y.1).hom, (β_ X.2 Y.2).hom) := rfl

/-- The componentwise braiding on `Vect_ℚ × Vect_ℚ` at `(ℚ, ℚ)`: its first component swaps the
tensor factors, `2 ⊗ 3 ↦ 3 ⊗ 2`. -/
theorem braidedCategoryProd_braiding_tmul :
    letI := DefectBordismFamily.braidedCategoryProd (C := ModuleCat.{0} ℚ)
      (C' := ModuleCat.{0} ℚ)
    ((β_ ((ModuleCat.of ℚ ℚ, ModuleCat.of ℚ ℚ) : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ)
      (ModuleCat.of ℚ ℚ, ModuleCat.of ℚ ℚ)).hom.1).hom ((2 : ℚ) ⊗ₜ (3 : ℚ)) =
      (3 : ℚ) ⊗ₜ (2 : ℚ) := rfl

/-- The componentwise symmetry: `β_{Y,X} ∘ β_{X,Y} = id` on `Vect_ℚ × Vect_ℚ`. -/
theorem symmetricCategoryProd_symmetry (X Y : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) :
    letI := DefectBordismFamily.symmetricCategoryProd (C := ModuleCat.{0} ℚ)
      (C' := ModuleCat.{0} ℚ)
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ := by
  let _ := DefectBordismFamily.symmetricCategoryProd (C := ModuleCat.{0} ℚ) (C' := ModuleCat.{0} ℚ)
  exact SymmetricCategory.symmetry X Y

/-- The diagonal fan `(D, 𝟙, 𝟙)` of the two-label datum `Bool` in `D⁰` is not a tensor product
`D ⊗ D`: there are two maps `D → D` (the identity and `not`) that no map `D → D` mediates. -/
theorem not_isTensorProduct_diag_bool :
    ¬ DefectData.IsTensorProduct
      (BinaryFan.mk
        (CategoryStruct.id (obj := DefectData.{0} 0) (⟨Bool, ⟨true⟩⟩ : {L : Type // Nonempty L}))
        (CategoryStruct.id (obj := DefectData.{0} 0) (⟨Bool, ⟨true⟩⟩ : {L : Type // Nonempty L})))
      := by
  rintro ⟨l⟩
  let D : DefectData.{0} 0 := (⟨Bool, ⟨true⟩⟩ : {L : Type // Nonempty L})
  let notHom : D ⟶ D := ⟨fun j => match j with
    | 0 => fun x => (!x : Bool)
    | _ + 1 => fun x => x, trivial⟩
  have h₁ := l.fac (BinaryFan.mk (𝟙 D) notHom) ⟨WalkingPair.left⟩
  have h₂ := l.fac (BinaryFan.mk (𝟙 D) notHom) ⟨WalkingPair.right⟩
  have e₁ := congrFun (congrFun (congrArg Subtype.val h₁) 0) true
  have e₂ := congrFun (congrFun (congrArg Subtype.val h₂) 0) true
  exact Bool.noConfusion (show true = false from e₁.symm.trans e₂)

/-- The identity `(Z ⊗ Z')(M) = Z(p₁ M) ⊗_k Z'(p₂ M)`. -/
theorem tensorFunctor_obj {n : ℕ} {B : DefectBordismFamily.{0, 0, 0} n} (Z Z' : DefectTQFT B ℚ)
    (c : BinaryFan Z.data Z'.data) (M : B.Bord c.pt) :
    (Z.tensorFunctor Z' c).obj M =
      Z.toFunctor.obj ((B.pairingAlongFan c).obj M).1 ⊗
        Z'.toFunctor.obj ((B.pairingAlongFan c).obj M).2 :=
  rfl

/-- `⊗_k` is symmetric: `tensorμ ≫ (β ⊗ β) = β ≫ tensorμ` in `Vect_k`. -/
theorem tensorμ_comp_tensorHom_braiding {k : Type} [Field k] (A A' X X' : ModuleCat.{0} k) :
    tensorμ A A' X X' ≫ ((β_ A X).hom ⊗ₘ (β_ A' X').hom) =
      (β_ (A ⊗ A') (X ⊗ X')).hom ≫ tensorμ X X' A A' := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro ab xy
  induction ab using TensorProduct.induction_on with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
  | tmul a b =>
    induction xy using TensorProduct.induction_on with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    | tmul x y => rfl

/-- `Z ⊗ Z'` is symmetric for every fan `c` (`h_*`, `Z`, `Z'` and `⊗_k` are). -/
theorem tensorFunctor_isBraidedMonoidal {n : ℕ} {B : DefectBordismFamily.{0, 0, 0} n}
    (Z Z' : DefectTQFT B ℚ) (c : BinaryFan Z.data Z'.data) :
    (Z.tensorFunctor Z' c).IsBraidedMonoidal := by
  let _ : (B.map (D' := Z.data) c.fst).Monoidal := (B.braided _).toMonoidal
  let _ : (B.map (D' := Z'.data) c.snd).Monoidal := (B.braided _).toMonoidal
  have key : ∀ (W : DefectTQFT B ℚ) (D : DefectData (n + 1)) (F : B.Bord D ⥤ B.Bord W.data)
      [F.Monoidal], F.IsBraidedMonoidal → ∀ X Y : B.Bord D,
      Functor.LaxMonoidal.μ W.toFunctor _ _ ≫ W.toFunctor.map (Functor.LaxMonoidal.μ F X Y)
        ≫ W.toFunctor.map (F.map (β_ X Y).hom) =
      (β_ _ _).hom ≫ Functor.LaxMonoidal.μ W.toFunctor _ _ ≫
        W.toFunctor.map (Functor.LaxMonoidal.μ F Y X) := by
    intro W D F _ hh X Y
    rw [← W.toFunctor.map_comp, hh X Y, W.toFunctor.map_comp, ← Category.assoc, W.isBraided,
      Category.assoc]
  have h₁ : (B.map (D' := Z.data) c.fst).IsBraidedMonoidal := fun X Y =>
    Functor.LaxBraided.braided (self := (B.braided c.fst).toLaxBraided) X Y
  have h₂ : (B.map (D' := Z'.data) c.snd).IsBraidedMonoidal := fun X Y =>
    Functor.LaxBraided.braided (self := (B.braided c.snd).toLaxBraided) X Y
  intro X Y
  dsimp only [DefectTQFT.tensorFunctor, DefectTQFT.instMonoidalTensorFunctor]
  simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Functor.prod'_map, tensor_map,
    Category.assoc, tensor_μ, Functor.prod'_μ_fst, Functor.prod'_μ_snd, Functor.prod'_obj,
    Functor.comp_obj, tensor_obj]
  rw [tensorHom_comp_tensorHom]
  simp only [Category.assoc]
  rw [key Z _ _ h₁, key Z' _ _ h₂, ← tensorHom_comp_tensorHom, ← Category.assoc,
    tensorμ_comp_tensorHom_braiding]
  simp only [Category.assoc]

/-- `1_D` sends every bordism to `id_k`. -/
theorem trivial_map {n : ℕ} {B : DefectBordismFamily.{0, 0, 0} n} (D : DefectData (n + 1))
    {X Y : B.Bord D} (f : X ⟶ Y) :
    (DefectTQFT.trivial (k := ℚ) D).toFunctor.map f = 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := rfl

/-- The multiplication of `1_D` is the unitor `λ_k : k ⊗ k ≅ k`. -/
theorem trivial_μ {n : ℕ} {B : DefectBordismFamily.{0, 0, 0} n} (D : DefectData (n + 1))
    (X Y : B.Bord D) : Functor.LaxMonoidal.μ (DefectTQFT.trivial (k := ℚ) D).toFunctor X Y =
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom := rfl

/-- Agreement with Mathlib: a braided functor (`Functor.Braided`) satisfies
`IsBraidedMonoidal`. -/
theorem isBraidedMonoidal_of_braided {C D : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] [Category D] [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D)
    [F.Braided] : F.IsBraidedMonoidal :=
  fun X Y => Functor.LaxBraided.braided X Y

/-- Agreement with Mathlib: `IsBraidedMonoidal` gives a `Functor.LaxBraided` with the same
`μ`. -/
theorem exists_laxBraided_of_isBraidedMonoidal {C D : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] [Category D] [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D)
    [F.Monoidal] (h : F.IsBraidedMonoidal) :
    ∃ L : F.LaxBraided, ∀ X Y,
      @Functor.LaxMonoidal.μ _ _ _ _ _ _ F L.toLaxMonoidal X Y = Functor.LaxMonoidal.μ F X Y :=
  ⟨{ toLaxMonoidal := inferInstance, braided := h }, fun _ _ => rfl⟩

/-- A morphism of identity theories is the identity on `Z(∅) = k` (monoidality). -/
theorem hom_trivial_app_unit {n : ℕ} {B : DefectBordismFamily.{0, 0, 0} n}
    {D D' : DefectData.{0} (n + 1)}
    (m : DefectTQFT.trivial (B := B) (k := ℚ) D ⟶ DefectTQFT.trivial D') :
    m.fiber.app (𝟙_ _) = 𝟙 _ := by
  have h := NatTrans.IsMonoidal.unit (τ := m.fiber)
  change 𝟙 _ ≫ m.fiber.app _ = 𝟙 _ ≫ 𝟙 _ at h
  simpa using h

/-- The zero transformation underlies no morphism of identity theories. -/
theorem not_hom_zero {n : ℕ} {B : DefectBordismFamily.{0, 0, 0} n}
    {D D' : DefectData.{0} (n + 1)}
    (m : DefectTQFT.trivial (B := B) (k := ℚ) D ⟶ DefectTQFT.trivial D') : m.fiber ≠ 0 := by
  intro h
  have h1 := hom_trivial_app_unit m
  rw [h, NatTrans.app_zero] at h1
  have := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ) => f.hom (1 : ℚ)) h1
  change (0 : ℚ) = 1 at this
  norm_num at this

/-- The identity morphism of the identity theory has identity components. -/
theorem id_fiber_app {n : ℕ} {B : DefectBordismFamily.{0, 0, 0} n} (D : DefectData.{0} (n + 1))
    (Y : B.Bord D) :
    (DefectTQFT.Hom.fiber (𝟙 (DefectTQFT.trivial (B := B) (k := ℚ) D))).app Y = 𝟙 _ := by
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  simp

/-- The composite of morphisms of identity theories has the composite components. -/
theorem comp_fiber_app {n : ℕ} {B : DefectBordismFamily.{0, 0, 0} n}
    {D D' D'' : DefectData.{0} (n + 1)}
    (m : DefectTQFT.trivial (B := B) (k := ℚ) D ⟶ DefectTQFT.trivial D')
    (m' : DefectTQFT.trivial (B := B) (k := ℚ) D' ⟶ DefectTQFT.trivial D'') (Y : B.Bord D) :
    (m ≫ m').fiber.app Y = m.fiber.app Y ≫ m'.fiber.app ((B.map m.base).obj Y) := by
  change m.fiber.app Y ≫ m'.fiber.app _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp

/-- The unit map of `1_D` is `id_k`. -/
theorem trivial_ε {n : ℕ} {B : DefectBordismFamily.{0, 0, 0} n} (D : DefectData.{0} (n + 1)) :
    Functor.LaxMonoidal.ε (DefectTQFT.trivial (B := B) (k := ℚ) D).toFunctor = 𝟙 _ := rfl

/-- Unit law on objects: `(1_U ⊗ Z)(M) = k ⊗ Z(p₂ M) ≅ Z(p₂ M)`. -/
theorem tensorFunctor_trivial_obj {n : ℕ} {B : DefectBordismFamily.{0, 0, 0} n}
    {U : DefectData.{0} (n + 1)} (Z : DefectTQFT B ℚ)
    (c : BinaryFan U Z.data) (M : B.Bord c.pt) :
    Nonempty (((DefectTQFT.trivial U).tensorFunctor Z c).obj M ≅
      Z.toFunctor.obj ((B.map c.snd).obj M)) := ⟨λ_ _⟩

/-- Equivalence is symmetric. -/
theorem equivalent_symm {n : ℕ} {B : DefectBordismFamily.{0, 0, 0} n} {Z Z' : DefectTQFT B ℚ}
    (h : Z.Equivalent Z') : Z'.Equivalent Z := ⟨h.2, h.1⟩

/-- Isomorphic defect TQFTs are equivalent. -/
theorem equivalent_of_iso {n : ℕ} {B : DefectBordismFamily.{0, 0, 0} n} {Z Z' : DefectTQFT B ℚ}
    (f : Z ⟶ Z') (g : Z' ⟶ Z) (_ : f ≫ g = 𝟙 _) (_ : g ≫ f = 𝟙 _) : Z.Equivalent Z' :=
  ⟨⟨f⟩, ⟨g⟩⟩

/-- For an invertible `Z`, the map `1 → Z ⊗ Z'` of the inverse pair is split by `Z ⊗ Z' → 1`. -/
theorem isInvertible_section {n : ℕ} {B : DefectBordismFamily.{0, 0, 0} n} {Z : DefectTQFT B ℚ}
    (h : Z.IsInvertible) : ∃ (Z' : DefectTQFT B ℚ) (c : BinaryFan Z.data Z'.data) (hc : _)
      (U : DefectData (n + 1)) (_ : U.IsTensorUnit)
      (g : DefectTQFT.trivial U ⟶ Z.tensor Z' c hc) (f : Z.tensor Z' c hc ⟶ _),
      g ≫ f = 𝟙 _ := by
  obtain ⟨Z', c, hc, U, hU, f, g, -, hgf⟩ := h
  exact ⟨Z', c, hc, U, hU, g, f, hgf⟩

/-- An invertible `Z` has `Z ⊗ Z' ∼ 1`. -/
theorem isInvertible_equivalent {n : ℕ} {B : DefectBordismFamily.{0, 0, 0} n} {Z : DefectTQFT B ℚ}
    (h : Z.IsInvertible) : ∃ (Z' : DefectTQFT B ℚ) (c : BinaryFan Z.data Z'.data) (hc : _)
      (U : DefectData (n + 1)) (_ : U.IsTensorUnit),
      (Z.tensor Z' c hc).Equivalent (DefectTQFT.trivial U) := by
  obtain ⟨Z', c, hc, U, hU, f, g, -⟩ := h
  exact ⟨Z', c, hc, U, hU, ⟨f⟩, ⟨g⟩⟩

/-- For `U` terminal, the fan `(U, 𝟙, 𝟙)` is a tensor product `U ⊗ U`. -/
theorem isTensorProduct_unit {n : ℕ} {U : DefectData.{0} n} (hU : U.IsTensorUnit) :
    DefectData.IsTensorProduct (BinaryFan.mk (𝟙 U) (𝟙 U)) := by
  obtain ⟨hU⟩ := hU
  exact ⟨BinaryFan.IsLimit.mk _ (fun f _ => f) (fun _ _ => Category.comp_id _)
    (fun _ _ => hU.hom_ext _ _) (fun _ _ _ h₁ _ => by simpa using h₁)⟩

/-- The `Ψ = 1` case: `1 = 1_U` (`U` terminal) is invertible, with inverse `1_U`, fan
`(U, 𝟙, 𝟙)` and fibers `λ_k`, `λ_k⁻¹`. -/
theorem isInvertible_trivial {n : ℕ} {B : DefectBordismFamily.{0, 0, 0} n}
    (U : DefectData.{0} (n + 1)) (hU : U.IsTensorUnit) :
    (DefectTQFT.trivial (B := B) (k := ℚ) U).IsInvertible := by
  have hext : ∀ {Z₁ Z₂ : DefectTQFT B ℚ} (a b : Z₁ ⟶ Z₂), a.base = b.base →
      HEq a.fiber b.fiber → a = b := by
    rintro _ _ ⟨_, _, _⟩ ⟨_, _, _⟩ rfl h
    cases eq_of_heq h
    rfl
  have hμ : tensorμ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ _) (𝟙_ _) (𝟙_ _) ≫
      ((λ_ (𝟙_ _)).hom ⊗ₘ (λ_ (𝟙_ _)).hom) = (λ_ (𝟙_ _)).hom ▷ _ ≫ (λ_ (𝟙_ _ ⊗ 𝟙_ _)).hom := by
    rw [tensor_left_unitality, hom_inv_whiskerRight_assoc]
  set Z := DefectTQFT.trivial (B := B) (k := ℚ) U
  have hc := isTensorProduct_unit hU
  let f : Z.tensor Z _ hc ⟶ Z :=
    { base := 𝟙 U
      fiber := { app := fun _ => (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom
                 naturality := fun _ _ _ => by
                   change (𝟙 _ ⊗ₘ 𝟙 _) ≫ (λ_ (𝟙_ _)).hom = (λ_ (𝟙_ _)).hom ≫ 𝟙 _
                   simp }
      isMonoidal := by
        apply (config := { synthAssignedInstances := false }) NatTrans.IsMonoidal.mk
        · change ((λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv ≫ ((𝟙 _ ≫ 𝟙 _) ⊗ₘ (𝟙 _ ≫ 𝟙 _))) ≫
            (λ_ (𝟙_ _)).hom = 𝟙 _ ≫ 𝟙 _
          simp
        · intro X Y
          change (tensorμ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ _) (𝟙_ _) (𝟙_ _) ≫
              (((λ_ (𝟙_ _)).hom ≫ 𝟙 _) ⊗ₘ ((λ_ (𝟙_ _)).hom ≫ 𝟙 _))) ≫ (λ_ (𝟙_ _)).hom =
            ((λ_ (𝟙_ _)).hom ⊗ₘ (λ_ (𝟙_ _)).hom) ≫ (λ_ (𝟙_ _)).hom ≫ 𝟙 _
          simp only [Category.comp_id]
          rw [hμ]
          monoidal }
  let g : Z ⟶ Z.tensor Z _ hc :=
    { base := 𝟙 U
      fiber := { app := fun _ => (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
                 naturality := fun _ _ _ => by
                   change 𝟙 _ ≫ (λ_ (𝟙_ _)).inv = (λ_ (𝟙_ _)).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _)
                   simp }
      isMonoidal := by
        apply (config := { synthAssignedInstances := false }) NatTrans.IsMonoidal.mk
        · change 𝟙 _ ≫ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv =
            ((λ_ (𝟙_ _)).inv ≫ ((𝟙 _ ≫ 𝟙 _) ⊗ₘ (𝟙 _ ≫ 𝟙 _))) ≫ (𝟙 _ ⊗ₘ 𝟙 _)
          simp
        · intro X Y
          change (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ≫ (λ_ (𝟙_ _)).inv =
            ((λ_ (𝟙_ _)).inv ⊗ₘ (λ_ (𝟙_ _)).inv) ≫ (tensorμ (𝟙_ _) (𝟙_ _) (𝟙_ _) (𝟙_ _) ≫
              (((λ_ (𝟙_ _)).hom ≫ 𝟙 _) ⊗ₘ ((λ_ (𝟙_ _)).hom ≫ 𝟙 _))) ≫ (𝟙 _ ⊗ₘ 𝟙 _)
          simp only [id_tensorHom_id, Category.comp_id]
          rw [hμ]
          monoidal }
  refine ⟨Z, _, hc, U, hU, f, g, hext _ _ rfl (heq_of_eq ?_), hext _ _ rfl (heq_of_eq ?_)⟩
  · refine NatTrans.ext (funext fun Y => ?_)
    change (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ≫ (λ_ (𝟙_ _)).inv ≫ 𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) =
      𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    rw [Iso.hom_inv_id_assoc]
  · refine NatTrans.ext (funext fun Y => ?_)
    change (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv ≫ (λ_ (𝟙_ _)).hom ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [Iso.inv_hom_id_assoc]

open ClosedOrientedManifold.Cobordism in
/-- `χ_sym(W) + χ(∂W) = 2χ(W)`. -/
theorem symmEulerChar_add {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{0} n}
    (W : ClosedOrientedManifold.Cobordism Y₀ Y₁) :
    symmEulerChar W + singularEulerChar (range W.inclIn ∪ range W.inclOut : Set W.W) =
      2 * singularEulerChar W.W := by
  unfold symmEulerChar; ring

open ClosedOrientedManifold.Cobordism in
/-- For the disc, relative to the Euler characteristics, `χ(W) = 1`, `χ(∂W) = 0` give
`χ_sym(W) = 2` (the values `χ(D²) = 1`, `χ(S¹) = 0` are not computed here). -/
theorem symmEulerChar_of_disc {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{0} n}
    (W : ClosedOrientedManifold.Cobordism Y₀ Y₁) (hW : singularEulerChar W.W = 1)
    (hbd : singularEulerChar (range W.inclIn ∪ range W.inclOut : Set W.W) = 0) :
    symmEulerChar W = 2 := by
  unfold symmEulerChar; rw [hW, hbd]; rfl

/-- Agreement: `singularEulerChar` is the library's `SimplePolyhedron.eulerChar`. -/
theorem singularEulerChar_eq_eulerChar (X : Type) [TopologicalSpace X] :
    singularEulerChar X = SimplePolyhedron.eulerChar X := rfl

open AlgebraicTopology in
/-- For a totally disconnected `Y`, `χ(Y) = dim_ℚ H₀(Y; ℚ) = dim_ℚ ⊕_Y ℚ`. -/
theorem singularEulerChar_eq_finrank (Y : Type) [TopologicalSpace Y]
    [TotallyDisconnectedSpace Y] :
    singularEulerChar Y =
      Module.finrank ℚ (∐ fun _ : Y => ModuleCat.of ℚ ℚ : ModuleCat.{0} ℚ) := by
  have : TotallyDisconnectedSpace (TopCat.of Y) := ‹TotallyDisconnectedSpace Y›
  have hz : ∀ k ≠ 0, Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of Y)) = 0 := fun k hk => by
    have := ModuleCat.isZero_iff_subsingleton.1
      (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℚ) k
        (ModuleCat.of ℚ ℚ) (TopCat.of Y) hk)
    exact Module.finrank_zero_of_subsingleton
  rw [singularEulerChar, GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ {0}
    ((GradedObject.finrankSupport_subset_iff _ _).2 fun k hk => hz k (by simpa using hk)),
    Finset.sum_singleton]
  simp only [ComplexShape.eulerCharSignsDownNat_χ, pow_zero, Units.val_one, one_mul]
  exact congrArg (fun m : ℕ => (m : ℤ)) (LinearEquiv.finrank_eq
    (singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ)
      (TopCat.of Y)).toLinearEquiv)

/-- `χ(∅) = 0`. -/
theorem singularEulerChar_of_isEmpty (Y : Type) [TopologicalSpace Y] [IsEmpty Y] :
    singularEulerChar Y = 0 := by
  have : TotallyDisconnectedSpace Y := ⟨fun _ _ _ => Set.subsingleton_of_subsingleton⟩
  rw [singularEulerChar_eq_finrank]
  have h : IsZero (∐ fun _ : Y => ModuleCat.of ℚ ℚ : ModuleCat.{0} ℚ) :=
    (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun i => isEmptyElim i)
  have := ModuleCat.isZero_iff_subsingleton.1 h
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]

/-- `χ(pt) = 1`. -/
theorem singularEulerChar_of_unique (Y : Type) [TopologicalSpace Y] [Unique Y] :
    singularEulerChar Y = 1 := by
  have : TotallyDisconnectedSpace Y := ⟨fun _ _ _ => Set.subsingleton_of_subsingleton⟩
  rw [singularEulerChar_eq_finrank, LinearEquiv.finrank_eq
    (coproductUniqueIso (fun _ : Y => ModuleCat.of ℚ ℚ)).toLinearEquiv, ModuleCat.of,
    Module.finrank_self, Nat.cast_one]

/-- Empty ends (`∂W = ∅`): `χ_sym(W) = 2χ(W)`. -/
theorem symmEulerChar_of_isEmpty {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{0} n} [IsEmpty Y₀]
    [IsEmpty Y₁] (W : ClosedOrientedManifold.Cobordism Y₀ Y₁) :
    W.symmEulerChar = 2 * singularEulerChar W.W := by
  have : IsEmpty (range W.inclIn ∪ range W.inclOut : Set W.W) :=
    ⟨fun ⟨_, hx⟩ => by rcases hx with ⟨y, -⟩ | ⟨y, -⟩ <;> exact isEmptyElim y⟩
  rw [ClosedOrientedManifold.Cobordism.symmEulerChar,
    singularEulerChar_of_isEmpty (range W.inclIn ∪ range W.inclOut : Set W.W), sub_zero]

/-- The one-object category `Discrete PUnit`, symmetric (all its hom-sets are subsingletons). -/
local instance pointSymmetric : SymmetricCategory (Discrete PUnit.{1}) where
  symmetry _ _ := Subsingleton.elim _ _

/-- Every object of `Discrete PUnit` is its own right dual (all hom-sets are subsingletons). -/
def pointExactPairing (X : Discrete PUnit.{1}) : ExactPairing X X where
  coevaluation' := ⟨⟨Subsingleton.elim _ _⟩⟩
  evaluation' := ⟨⟨Subsingleton.elim _ _⟩⟩
  coevaluation_evaluation' := Subsingleton.elim _ _
  evaluation_coevaluation' := Subsingleton.elim _ _

/-- The one-object category `Discrete PUnit` is rigid: every object is its own dual. -/
local instance pointRigid : RigidCategory (Discrete PUnit.{1}) where
  rightDual X := { rightDual := X, exact := pointExactPairing X }
  leftDual X := { leftDual := X, exact := pointExactPairing X }

/-- The degenerate family: every `Bord^def_1(D)` is the one-object category and every `h_*` is
the identity functor. Not the source's `Bord^def`; it shows the fields are jointly satisfiable. -/
def pointFamily : DefectBordismFamily.{0, 0, 0} 0 where
  Bord _ := Discrete PUnit.{1}
  rigid _ := (inferInstance : RigidCategory (Discrete PUnit.{1}))
  map _ := 𝟭 _
  braided _ := inferInstance
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  isMonoidal_mapId _ := ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  isMonoidal_mapComp _ _ := ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  mapId_app _ _ := ⟨rfl, rfl⟩
  mapComp_app _ _ _ := ⟨rfl, rfl⟩

/-- `1`-dimensional defect data with one line label and no point defects. -/
def lineData : DefectData.{0} 1 :=
  (⟨unitData, PEmpty, ⟨PEmpty.elim, fun x => x.elim⟩⟩ : (defectLevel 0).NextData)

/-- The degenerate defect TQFT: `1_D` on the degenerate family, `D = lineData`. -/
def pointTQFT : DefectTQFT pointFamily ℚ := DefectTQFT.trivial lineData

/-- The degenerate morphism of defect TQFTs: the identity of `pointTQFT`. -/
def pointTQFTHom : DefectTQFT.Hom pointTQFT pointTQFT := 𝟙 pointTQFT

/-- The unit `1 = 1_{D^id}` has data `D^id` and sends every bordism to `id_k`. -/
theorem unit_data_map {n : ℕ} {B : DefectBordismFamily.{0, 0, 0} n} (U : DefectData.{0} (n + 1))
    (hU : U.IsTensorUnit) :
    (DefectTQFT.unit (B := B) (k := ℚ) U hU).data = U ∧
      ∀ {X Y : B.Bord U} (f : X ⟶ Y),
        (DefectTQFT.unit (B := B) (k := ℚ) U hU).toFunctor.map f = 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) :=
  ⟨rfl, fun _ => rfl⟩

/-- The unit over the one-point family and the one-dimensional `D^id` with one line label and
one point label (written out) is invertible. -/
theorem isInvertible_unit_pointFamily :
    ∃ (U : DefectData.{0} 1) (hU : U.IsTensorUnit),
      (DefectTQFT.unit (B := pointFamily) (k := ℚ) U hU).IsInvertible :=
  ⟨idData, isTensorUnit_idData, isInvertible_trivial idData isTensorUnit_idData⟩

/-- On the degenerate family: `1 = 1_{D^id}`, `D^id = idData`, is invertible. -/
theorem isInvertible_trivial_idData :
    (DefectTQFT.trivial (B := pointFamily) (k := ℚ) idData).IsInvertible :=
  isInvertible_trivial idData isTensorUnit_idData

/-- The Euler characteristic of the one-point space is `1`: `H₀(pt; ℚ) = ℚ` and every higher
`H_k(pt; ℚ)` vanishes, as the simplex count of a point gives.
Catalogue: qt-def-euler-characteristic. -/
theorem singularEulerChar_punit : singularEulerChar PUnit.{1} = 1 :=
  singularEulerChar_of_unique PUnit.{1}

/-- The Euler characteristic of the empty space is `0`: every `H_k(∅; ℚ)` vanishes.
Catalogue: qt-def-euler-characteristic. -/
theorem singularEulerChar_pempty : singularEulerChar PEmpty.{1} = 0 :=
  singularEulerChar_of_isEmpty PEmpty.{1}

/-- `P` is symmetric for the componentwise braiding also for a family whose bordism categories
lie in `Type 1` with hom-types in `Type 1`: `μ_{X,Y} ≫ P(β_{X,Y}) = β_{P X, P Y} ≫ μ_{Y,X}`. -/
theorem projection_isBraidedMonoidal_univ {n : ℕ} (B : DefectBordismFamily.{0, 1, 1} n)
    {D D' : DefectData (n + 1)} (c : BinaryFan D D') (hc : DefectData.IsTensorProduct c) :
    letI := DefectBordismFamily.braidedCategoryProd (C := B.Bord D) (C' := B.Bord D')
    (B.projection c hc).IsBraidedMonoidal := by
  intro X Y
  let _ : (B.map (D' := D) c.fst).Monoidal := (B.braided _).toMonoidal
  let _ : (B.map (D' := D') c.snd).Monoidal := (B.braided _).toMonoidal
  refine Prod.ext ?_ ?_
  · dsimp only [DefectBordismFamily.projection, DefectBordismFamily.pairingAlongFan,
      DefectBordismFamily.instMonoidalProjection]
    rw [prod_comp_fst, prod_comp_fst, Functor.prod'_μ_fst, Functor.prod'_μ_fst]
    simp only [Functor.prod'_map]
    exact Functor.LaxBraided.braided (self := (B.braided c.fst).toLaxBraided) X Y
  · dsimp only [DefectBordismFamily.projection, DefectBordismFamily.pairingAlongFan,
      DefectBordismFamily.instMonoidalProjection]
    rw [prod_comp_snd, prod_comp_snd, Functor.prod'_μ_snd, Functor.prod'_μ_snd]
    simp only [Functor.prod'_map]
    exact Functor.LaxBraided.braided (self := (B.braided c.snd).toLaxBraided) X Y

end DefectFunctorSanity

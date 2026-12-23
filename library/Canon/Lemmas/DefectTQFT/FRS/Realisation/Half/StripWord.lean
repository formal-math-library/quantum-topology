/-
The morphisms absorbed into a line with a field.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Model
import Canon.Lemmas.DefectTQFT.FRS.Slicing.ModulePlane
import Canon.Lemmas.DefectTQFT.FRS.Slicing.ModuleWord

/-!
# Absorbed ends of a line with a field

The line of a strip starts with the row at the bottom, on which the algebra acts through the
source module, and after the field it is one module, on which the algebra acts through the target.
Vertices on the line carry either end to one that is comultiplied, and the field carries the
first to the second.

## Main definitions

* `DefectTQFT.FRS.StripAbsorbs`: the two ends.

## Main results

* `DefectTQFT.FRS.StripAbsorbs.fan`: vertices on the line.
* `DefectTQFT.FRS.StripAbsorbs.field`: the field.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Set RibbonGraphB Autonomous
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork (row lineHom spreadTail coaction actBeside)

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section Fan

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (A M : C) [FrobeniusObj A] [ModObj A M]

/-- The vertices of a fan, one after the other, beside further points. -/
def lineSpread (rest : List (C × Bool)) : ∀ n : ℕ, listObj signedObj ((M, true) :: rest) ⟶
    listObj signedObj (row A (List.replicate n true) ++ (M, true) :: rest)
  | 0 => 𝟙 _
  | n + 1 => coaction A M ▷ listObj signedObj rest ≫ (α_ _ _ _).hom ≫ A ◁ lineSpread rest n

/-- The fan as vertices one after the other. -/
theorem boundaryFan_whiskerRight (rest : List (C × Bool)) : ∀ (n : ℕ)
    (h : tensorList (List.replicate n A ++ [M]) =
      tensorList ((row A (List.replicate n true) ++ [(M, true)]).map signedObj)),
    (boundaryFan A M n ≫ eqToHom h ≫
        (tensorListIso signedObj (row A (List.replicate n true) ++ [(M, true)])).hom) ▷
          listObj signedObj rest ≫
        (appIso signedObj (row A (List.replicate n true) ++ [(M, true)]) rest).inv ≫
          (castIso signedObj (List.append_assoc _ _ _)).hom = lineSpread A M rest n
  | 0, _ => by
    show (𝟙 M ≫ 𝟙 M ≫ (ρ_ M).inv ≫ M ◁ 𝟙 (𝟙_ C)) ▷ _ ≫
      ((α_ M (𝟙_ C) _).hom ≫ M ◁ (λ_ _).hom) ≫ 𝟙 _ = 𝟙 (M ⊗ listObj signedObj rest)
    monoidal
  | n + 1, h => by
    have hl : List.replicate n A ++ [M] =
        (row A (List.replicate n true) ++ [(M, true)]).map signedObj := by
      rw [List.map_append, List.map_map, List.map_replicate]
      rfl
    have e : boundaryFan A M (n + 1) ≫ eqToHom h ≫
        (tensorListIso signedObj (row A (List.replicate (n + 1) true) ++ [(M, true)])).hom =
      coaction A M ≫ A ◁ (boundaryFan A M n ≫ eqToHom (congrArg tensorList hl) ≫
        (tensorListIso signedObj (row A (List.replicate n true) ++ [(M, true)])).hom) := by
      cases n with
      | zero =>
        have : ∀ {Z Q : C} (c : M ⟶ A ⊗ Z) (t : Z ⟶ Q),
            c ≫ 𝟙 _ ≫ 𝟙 _ ≫ A ◁ t = c ≫ A ◁ (𝟙 Z ≫ 𝟙 Z ≫ t) := by simp
        exact this (coaction A M) (tensorListIso signedObj [(M, true)]).hom
      | succ n =>
        have : ∀ {Z P Q R : C} (c : M ⟶ A ⊗ Z) (f : Z ⟶ P) (g : P ⟶ Q) (t : Q ⟶ R),
            (c ≫ A ◁ f) ≫ A ◁ g ≫ 𝟙 _ ≫ A ◁ t = c ≫ A ◁ (f ≫ g ≫ t) := by simp
        have he : eqToHom h = A ◁ eqToHom (congrArg tensorList hl) :=
          (whiskerLeft_eqToHom A _).symm
        rw [he]
        exact this (coaction A M) (boundaryFan A M (n + 1)) _ _
    have hc : (castIso signedObj (List.append_assoc (row A (List.replicate (n + 1) true))
        [(M, true)] rest)).hom = signedObj (A, true) ◁ (castIso signedObj
          (List.append_assoc (row A (List.replicate n true)) [(M, true)] rest)).hom :=
      castIso_cons signedObj (A, true) _
    have key : ∀ {P Q R L : C} (c : M ⟶ A ⊗ M) (G : M ⟶ P) (B : P ⊗ L ⟶ Q) (D : Q ⟶ R),
        (c ≫ A ◁ G) ▷ L ≫ ((α_ A P L).hom ≫ A ◁ B) ≫ A ◁ D =
          c ▷ L ≫ (α_ A M L).hom ≫ A ◁ (G ▷ L ≫ B ≫ D) := by simp
    show _ = coaction A M ▷ _ ≫ (α_ _ _ _).hom ≫ A ◁ lineSpread A M rest n
    rw [e, hc, ← boundaryFan_whiskerRight rest n (congrArg tensorList hl)]
    exact key _ _ _ _

/-- Vertices on a line spread an absorbed end which commutes with one of them. -/
theorem comp_lineHom_boundaryFan {R : C} (rest : List (C × Bool))
    (φ : A ⊗ R ⟶ listObj signedObj ((M, true) :: rest))
    (hφ : φ ≫ coaction A M ▷ listObj signedObj rest ≫ (α_ _ _ _).hom =
      Δ[A] ▷ R ≫ (α_ A A R).hom ≫ A ◁ φ) (n : ℕ)
    (g : tensorList ([(M, true)].map signedObj) ⟶
      tensorList ((row A (List.replicate n true) ++ [(M, true)]).map signedObj))
    (hg : Arrow.mk g = Arrow.mk (boundaryFan A M n)) :
    φ ≫ lineHom g rest ≫ (castIso signedObj (List.append_assoc _ _ _)).hom =
      spreadTail A ((M, true) :: rest) φ n := by
  have hl : List.replicate n A ++ [M] =
      (row A (List.replicate n true) ++ [(M, true)]).map signedObj := by
    rw [List.map_append, List.map_map, List.map_replicate]
    rfl
  have key : ∀ {P Q : C} (e : P = Q) (f : M ⟶ P), Arrow.mk (f ≫ eqToHom e) = Arrow.mk f := by
    rintro P Q rfl f
    simp
  obtain rfl : g = boundaryFan A M n ≫ eqToHom (congrArg tensorList hl) :=
    (Arrow.mk_inj _ _).1 (hg.trans (key _ _).symm)
  have h₁ : (appIso signedObj [(M, true)] rest).hom ≫
      (tensorListIso signedObj [(M, true)]).inv ▷ listObj signedObj rest =
        𝟙 (M ⊗ listObj signedObj rest) := by
    show (M ◁ (λ_ _).inv ≫ (α_ M (𝟙_ C) _).inv) ≫ (M ◁ 𝟙 (𝟙_ C) ≫ (ρ_ M).hom) ▷ _ = _
    monoidal
  have drop : ∀ {P Q S T L : C} (u : M ⊗ L ⟶ P ⊗ L) (t : P ⟶ M) (f : M ⟶ Q) (g : Q ⟶ S)
      (b : S ⊗ L ⟶ T) {T' : C} (d : T ⟶ T'), u ≫ t ▷ L = 𝟙 _ →
        (u ≫ (t ≫ f ≫ g) ▷ L ≫ b) ≫ d = (f ≫ g) ▷ L ≫ b ≫ d := fun u t f g b _ d hu => by
    rw [comp_whiskerRight, Category.assoc, Category.assoc, Category.assoc, reassoc_of% hu]
  have hH : lineHom (a := [(M, true)]) (boundaryFan A M n ≫ eqToHom (congrArg tensorList hl))
      rest ≫ (castIso signedObj (List.append_assoc _ _ _)).hom = lineSpread A M rest n := by
    rw [← boundaryFan_whiskerRight A M rest n (congrArg tensorList hl),
      ← Category.assoc (boundaryFan A M n)]
    exact drop _ _ _ _ _ _ h₁
  erw [hH]
  clear key hg hH hl
  induction n with
  | zero => exact Category.comp_id φ
  | succ n ih =>
    show φ ≫ coaction A M ▷ listObj signedObj rest ≫ (α_ _ _ _).hom ≫ A ◁ lineSpread A M rest n =
      Δ[A] ▷ R ≫ (α_ A A R).hom ≫ A ◁ spreadTail A _ φ n
    have key : ∀ {L Q T : C} (φ : A ⊗ R ⟶ L) (c : L ⟶ Q) (d : Q ⟶ A ⊗ L) (G : L ⟶ T),
        φ ≫ c ≫ d = Δ[A] ▷ R ≫ (α_ A A R).hom ≫ A ◁ φ →
          φ ≫ c ≫ d ≫ A ◁ G = Δ[A] ▷ R ≫ (α_ A A R).hom ≫ A ◁ (φ ≫ G) := fun φ c d G h => by
      rw [reassoc_of% h, MonoidalCategory.whiskerLeft_comp]
    rw [← ih]
    exact key _ _ _ _ hφ

end Fan

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] (X : WorldSheet k A)

/-- The ends absorbed into a line that rises from `src`, with a field among `P` on it: the row
`w` at the bottom with the action on `src`, and the target of the field with the action there. -/
def StripAbsorbs (P : X.Bdry → Prop) (src : Mod C A) (w τ : List (C × Bool))
    (φ : A ⊗ listObj signedObj w ⟶ listObj signedObj τ) : Prop :=
  (∃ (u : List (C × Bool)) (hw : w = (src.X, true) :: u) (hτ : τ = w),
    φ = A ◁ (castIso signedObj hw).hom ≫ actBeside A src.X (listObj signedObj u) ≫
      (castIso signedObj (hw.symm.trans hτ.symm)).hom) ∨
  ∃ β, P β ∧ ∃ (hw : w = [((X.bdrySource β).X, true), (X.bdryColour β, true)])
      (hτ : τ = [((X.bdryTarget β).X, true)]),
    φ = A ◁ ((castIso signedObj hw).hom ≫ (X.bdrySource β).X ◁ (ρ_ (X.bdryColour β)).hom ≫
        X.bdryField β) ≫ γ[A, (X.bdryTarget β).X] ≫ (ρ_ _).inv ≫
      (castIso signedObj hτ.symm).hom

namespace StripAbsorbs

variable {X} {P : X.Bdry → Prop} {src : Mod C A} {w τ : List (C × Bool)}

/-- An absorbed end is determined by its row. -/
theorem unique (hP : ∀ β β', P β → P β' → β = β') {φ φ' : A ⊗ listObj signedObj w ⟶ _}
    (h : StripAbsorbs X P src w τ φ) (h' : StripAbsorbs X P src w τ φ') : φ = φ' := by
  rcases h with ⟨u, hw, hτ, rfl⟩ | ⟨β, hβ, hw, hτ, rfl⟩ <;>
    rcases h' with ⟨u', hw', hτ', rfl⟩ | ⟨β', hβ', hw', hτ', rfl⟩
  · obtain rfl : u = u' := by simpa using hw.symm.trans hw'
    rfl
  · exact absurd (congrArg List.length (hτ.symm.trans hτ')) (by rw [hw']; simp)
  · exact absurd (congrArg List.length (hτ.symm.trans hτ')) (by rw [hw]; simp)
  · obtain rfl := hP β β' hβ hβ'
    rfl

/-- The row at the bottom is absorbed, and the unit does nothing there. -/
theorem exists_start (P : X.Bdry → Prop) {u : List (C × Bool)} (hw : w = (src.X, true) :: u) :
    ∃ φ, StripAbsorbs X P src w w φ ∧
      η[A] ▷ listObj signedObj w ≫ φ = (λ_ _).hom := by
  refine ⟨_, Or.inl ⟨u, hw, rfl, rfl⟩, ?_⟩
  subst hw
  show η[A] ▷ (src.X ⊗ listObj signedObj u) ≫ A ◁ 𝟙 _ ≫
    ((α_ A src.X (listObj signedObj u)).inv ≫ γ[A, src.X] ▷ _) ≫ 𝟙 _ = _
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight,
    show η[A] ▷ src.X ≫ γ[A, src.X] = (λ_ src.X).hom from ModObj.one_smul (M := A) src.X,
    leftUnitor_tensor_hom]
  rfl

/-- A vertex on the line commutes with the absorbed end. -/
theorem fan {L : Mod C A} {rest : List (C × Bool)}
    {φ : A ⊗ listObj signedObj w ⟶ listObj signedObj ((L.X, true) :: rest)}
    (h : StripAbsorbs X P src w ((L.X, true) :: rest) φ)
    (hsrc : (L.X, true) :: rest = w → L = src)
    (htgt : ∀ β, P β → w.length = 2 → rest = [] → L = X.bdryTarget β) (n : ℕ)
    (g : tensorList ([(L.X, true)].map signedObj) ⟶
      tensorList ((row A (List.replicate n true) ++ [(L.X, true)]).map signedObj))
    (hg : Arrow.mk g = Arrow.mk (boundaryFan A L.X n)) :
    φ ≫ lineHom g rest ≫ (castIso signedObj (List.append_assoc _ _ _)).hom =
      spreadTail A ((L.X, true) :: rest) φ n := by
  refine comp_lineHom_boundaryFan A L.X rest φ ?_ n g hg
  rcases h with ⟨u, hw, hτ, rfl⟩ | ⟨β, hβ, hw, hτ, rfl⟩
  · obtain rfl := hsrc hτ
    subst hw
    obtain rfl : rest = u := by simpa using hτ
    show (A ◁ 𝟙 _ ≫ actBeside A L.X _ ≫ 𝟙 _) ≫ _ = _ ≫ _ ≫ A ◁ (A ◁ 𝟙 _ ≫ actBeside A L.X _ ≫ 𝟙 _)
    simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
    exact FrobeniusNetwork.actBeside_comp_coaction A L.X _
  · obtain ⟨-, rfl⟩ := List.cons.inj hτ
    obtain rfl := htgt β hβ (by rw [hw]; rfl) rfl
    generalize (castIso signedObj hw).hom ≫ _ = χ
    show (A ◁ χ ≫ γ[A, (X.bdryTarget β).X] ≫ (ρ_ _).inv ≫ 𝟙 _) ≫
        coaction A (X.bdryTarget β).X ▷ 𝟙_ C ≫ (α_ A (X.bdryTarget β).X (𝟙_ C)).hom =
      Δ[A] ▷ _ ≫ (α_ _ _ _).hom ≫
        A ◁ (A ◁ χ ≫ γ[A, (X.bdryTarget β).X] ≫ (ρ_ (X.bdryTarget β).X).inv ≫ 𝟙 _)
    simp only [Category.comp_id, Category.assoc]
    erw [← rightUnitor_inv_naturality_assoc,
      reassoc_of% (FrobeniusNetwork.action_comp_coaction A (X.bdryTarget β).X)]
    rw [whisker_exchange_assoc]
    monoidal

/-- The field carries the bottom end to the one of its target. -/
theorem field {β : X.Bdry} (hβ : P β) (hsrc : X.bdrySource β = src) (hlen : w.length ≤ 2)
    {rest : List (C × Bool)}
    {φ : A ⊗ listObj signedObj w ⟶
      listObj signedObj ([((X.bdrySource β).X, true), (X.bdryColour β, true)] ++ rest)}
    (h : StripAbsorbs X P src w
      ([((X.bdrySource β).X, true), (X.bdryColour β, true)] ++ rest) φ)
    (g : tensorList ([((X.bdrySource β).X, true), (X.bdryColour β, true)].map signedObj) ⟶
      tensorList ((row A (List.replicate 0 true) ++ [((X.bdryTarget β).X, true)]).map signedObj))
    (hg : Arrow.mk g = Arrow.mk (X.bdryField β)) :
    ∃ φ', StripAbsorbs X P src w (((X.bdryTarget β).X, true) :: rest) φ' ∧
      φ ≫ lineHom g rest ≫ (castIso signedObj (List.append_assoc _ _ _)).hom = φ' := by
  rcases h with ⟨u, hw, hτ, rfl⟩ | ⟨β', -, -, hτ, -⟩
  swap
  · exact absurd (congrArg List.length hτ) (by simp)
  obtain rfl : rest = [] := List.length_eq_zero_iff.1 (by
    have := congrArg List.length hτ
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega)
  obtain rfl : g = X.bdryField β := (Arrow.mk_inj _ _).1 hg
  subst hsrc
  obtain rfl : u = [(X.bdryColour β, true)] := by simpa using (hw.symm.trans hτ.symm)
  subst hw
  refine ⟨_, Or.inr ⟨β, hβ, rfl, rfl, rfl⟩, ?_⟩
  have hlin := X.bdryField_mem β
  change A ◁ X.bdryField β ≫ _ = _ at hlin
  generalize hψ : X.bdryField β = ψ at hlin
  have alg : ∀ {M U N : C} (ψ : M ⊗ U ⟶ N) (γM : A ⊗ M ⟶ M) (γN : A ⊗ N ⟶ N),
      A ◁ ψ ≫ γN = (α_ A M U).inv ≫ γM ▷ U ≫ ψ →
      ((α_ A M (U ⊗ 𝟙_ C)).inv ≫ γM ▷ (U ⊗ 𝟙_ C)) ≫
          ((M ◁ (U ◁ (λ_ (𝟙_ C)).inv ≫ (α_ U (𝟙_ C) (𝟙_ C)).inv) ≫ (α_ M (U ⊗ 𝟙_ C) (𝟙_ C)).inv) ≫
            ((M ◁ (U ◁ 𝟙 (𝟙_ C) ≫ (ρ_ U).hom) ≫ 𝟙 _) ≫ ψ ≫ ((ρ_ N).inv ≫ N ◁ 𝟙 (𝟙_ C))) ▷ 𝟙_ C ≫
              ((α_ N (𝟙_ C) (𝟙_ C)).hom ≫ N ◁ (λ_ (𝟙_ C)).hom)) =
        A ◁ (M ◁ (ρ_ U).hom ≫ ψ) ≫ γN ≫ (ρ_ N).inv := by
    intro M U N ψ γM γN hlin
    conv_rhs => rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% hlin,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id,
      comp_whiskerRight, Category.assoc]
    monoidal
  simp only [castIso_refl, Iso.refl_hom, MonoidalCategory.whiskerLeft_id]
  show (𝟙 _ ≫ actBeside A (X.bdrySource β).X _ ≫ 𝟙 _) ≫
      lineHom (a := [((X.bdrySource β).X, true), (X.bdryColour β, true)])
        (b := [((X.bdryTarget β).X, true)]) ψ [] ≫ 𝟙 _ =
    A ◁ (𝟙 _ ≫ _) ≫ _ ≫ _ ≫ 𝟙 _
  erw [Category.comp_id, Category.comp_id, Category.comp_id, Category.id_comp, Category.id_comp]
  exact alg ψ γ[A, (X.bdrySource β).X] γ[A, (X.bdryTarget β).X] hlin

end StripAbsorbs

end DefectTQFT.FRS

end

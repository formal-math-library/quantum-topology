import Canon.CategoryTheory.Bicategory.Monoidal.Free
import Mathlib.CategoryTheory.SingleObj

universe w₁ v₁ u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.FreeSanity

local notation "BW" => FreeMonoidalCategory
local notation "⌜" f "⌝" => Sigma.mk _ (Sigma.mk _ f)

/-- `Perm Bool` is commutative. -/
theorem permBool_mul_comm (a b : Equiv.Perm Bool) : a * b = b * a := by
  revert a b; decide

/-- The delooping of `Perm Bool`. -/
def Deloop : Type := Unit

/-- Its object. -/
def pt : Deloop := ()

instance : Bicategory.{0, 0} Deloop where
  Hom _ _ := SingleObj (Equiv.Perm Bool)
  id _ := SingleObj.star _
  comp _ _ := SingleObj.star _
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; exact permBool_mul_comm _ _
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- The tensor `(η, θ) ↦ ηθ`. -/
def T₀ : Deloop × Deloop ⥤ᵖ Deloop where
  obj _ := pt
  map _ := SingleObj.star _
  map₂ η := (show Equiv.Perm Bool from η.1) * (show Equiv.Perm Bool from η.2)
  map₂_id _ := rfl
  map₂_comp η θ := congrArg
    (fun x => (show Equiv.Perm Bool from θ.1) * x * (show Equiv.Perm Bool from η.2))
    (permBool_mul_comm η.1 θ.2)
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

/-- The strong transformation with identity components and cells between pseudofunctors into
`Deloop` with the same values on 2-cells and constraints. -/
def trivTrans {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ Deloop)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : Equiv.Perm Bool) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : Equiv.Perm Bool) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : Equiv.Perm Bool) = (G.mapComp f g).hom) :
    Pseudofunctor.StrongTrans F G where
  app _ := SingleObj.star _
  naturality _ := Iso.refl _
  naturality_naturality η := h₂ η
  naturality_id a := (hI a).symm
  naturality_comp f g := (hC f g).symm

/-- The adjoint equivalence built from `trivTrans`. -/
def trivEquiv {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ Deloop)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : Equiv.Perm Bool) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : Equiv.Perm Bool) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : Equiv.Perm Bool) = (G.mapComp f g).hom) :
    Bicategory.Equivalence F G :=
  Equivalence.mkOfAdjointifyCounit (f := trivTrans F G h₂ hI hC)
    (g := trivTrans G F (fun η => (h₂ η).symm) (fun a => (hI a).symm) fun f g => (hC f g).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)

/-- Tensor and associator of the test model. -/
def S₀ : TensorAssociator Deloop :=
  ⟨T₀, trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

/-- Unit and unitors of the test model. -/
def U₀ : TensorUnit S₀ :=
  ⟨pt, trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl),
    trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

/-- The invertible 2-cell with value `p`. -/
def isoOf {a b : Deloop} {x y : a ⟶ b} (p : Equiv.Perm Bool) : x ≅ y :=
  ⟨p, (show Equiv.Perm Bool from p⁻¹), inv_mul_cancel p, mul_inv_cancel p⟩

/-- The pentagonator with constant value `p`. -/
def pent₀ (p : Equiv.Perm Bool) : Pentagonator S₀ := ⟨fun _ _ _ _ => isoOf p, fun _ _ _ _ => rfl⟩

/-- The 2-unitors with constant values `l`, `m`, `r`. -/
def ν₀ (l m r : Equiv.Perm Bool) : TwoUnitors U₀ :=
  ⟨fun _ _ => isoOf l, fun _ _ => rfl, fun _ _ => isoOf m, fun _ _ => rfl, fun _ _ => isoOf r,
    fun _ _ => rfl⟩

/-- The value in `Perm Bool` of a 2-cell of `Deloop`. -/
def v {a b : Deloop} {x y : a ⟶ b} (η : x ⟶ y) : Equiv.Perm Bool := η

/-- The test monoidal bicategory: `Deloop` with all structure cells trivial. -/
def M₀ : MonoidalBicategory Deloop where
  toTensorAssociator := S₀
  pentagonator := pent₀ 1
  associahedron := fun _ _ _ _ _ => rfl
  tensorUnit := U₀
  twoUnitors := ν₀ 1 1 1
  unitPrism₂ := fun _ _ _ => rfl
  unitPrism₃ := fun _ _ _ => rfl

/-- The 1-truncated test datum: one generating object, no generating 1-cells. -/
def G₁t : MonoidalGeneratingDatum₁.{0} where
  gen₀ := PUnit
  gen₁ := PEmpty
  src := PEmpty.elim
  tgt := PEmpty.elim

/-- The identity sentence `id_X` on the generating object. -/
def idX : G₁t.BinarySentence (.of PUnit.unit) (.of PUnit.unit) := .word (.id _)

/-- The test datum: one generating 2-cell `ζ : id_X ⇒ id_X`. -/
def Gt : MonoidalGeneratingDatum.{0} where
  trunc₁ := G₁t
  gen₂ := PUnit
  src₂ _ := ⌜idX⌝
  tgt₂ _ := ⌜idX⌝
  src_src₂ _ := rfl
  tgt_src₂ _ := rfl

/-- The interpretation of `Gt` in `M₀` sending `ζ` to the swap of `Bool`. -/
def κ₀ : MonoidalGeneratingDatum.Interpretation M₀ Gt where
  obj _ := pt
  hom f := PEmpty.elim f
  hom₂ _ := sigmaCellMk (a := pt) (b := pt) (f := SingleObj.star _) (g := SingleObj.star _)
    (Equiv.swap true false : Equiv.Perm Bool)

section Free

/-- `x⁻¹ x ~ id` for every constraint symbol `x` of Tables 4–6 (Def. A.4). -/
theorem freeRel_symInv_comp_sym {G : MonoidalGeneratingDatum.{u}} {X Y : BW G.trunc₁.gen₀}
    {f : G.trunc₁.BinarySentence X Y} {t : Σ X Y : BW G.trunc₁.gen₀, G.trunc₁.BinarySentence X Y}
    (x : G.trunc₁.ConstraintSymbol ⌜f⌝ t) :
    G.FreeRel (.cons (.word (.symInv x)) (.single (.word (.sym x))))
      (.single (.word (.sym (.id f)))) := by
  intro B _ M κ
  exact (G.trunc₁.evalConstraint M κ.obj κ.hom x).hom_inv_id

/-- `x x⁻¹ ~ id` for every constraint symbol `x` of Tables 4–6 (Def. A.4). -/
theorem _root_.ComplementaryLemmas.FreeBicategory.freeRel_sym_comp_symInv {G : MonoidalGeneratingDatum.{u}}
    {X Y : BW G.trunc₁.gen₀} {f g : G.trunc₁.BinarySentence X Y}
    (x : G.trunc₁.ConstraintSymbol ⌜f⌝ ⌜g⌝) :
    G.FreeRel (.cons (.word (.sym x)) (.single (.word (.symInv x))))
      (.single (.word (.sym (.id g)))) :=
  fun _ _ M κ => (G.trunc₁.evalConstraint M κ.obj κ.hom x).inv_hom_id

/-- `~` is an equivalence relation (Def. A.4). -/
theorem _root_.ComplementaryLemmas.FreeBicategory.equivalence_freeRel (G : MonoidalGeneratingDatum.{u})
    (s t : Σ X Y : BW G.trunc₁.gen₀, G.trunc₁.BinarySentence X Y) :
    _root_.Equivalence fun p q : G.BinarySentence s t => G.FreeRel p q where
  refl _ _ _ _ _ := rfl
  symm h B _ M κ := (h B M κ).symm
  trans h h' B _ M κ := (h B M κ).trans (h' B M κ)

/-- `~` is closed under vertical composition (Def. A.4). -/
theorem _root_.ComplementaryLemmas.FreeBicategory.freeRel_vcomp {G : MonoidalGeneratingDatum.{u}}
    {r s t : Σ X Y : BW G.trunc₁.gen₀, G.trunc₁.BinarySentence X Y}
    {p p' : G.BinarySentence s t} {q q' : G.BinarySentence r s}
    (hp : G.FreeRel p p') (hq : G.FreeRel q q') : G.FreeRel (p.vcomp q) (p'.vcomp q') := by
  intro B _ M κ
  rw [ComplementaryLemmas.evalSentence_vcomp, ComplementaryLemmas.evalSentence_vcomp, hp B M κ, hq B M κ]

/-- `~` is closed under horizontal composition `∗` (Def. A.4). -/
theorem _root_.ComplementaryLemmas.FreeBicategory.freeRel_hcomp {G : MonoidalGeneratingDatum.{u}}
    {X Y Z : BW G.trunc₁.gen₀} {f f' : G.trunc₁.BinarySentence X Y}
    {g g' : G.trunc₁.BinarySentence Y Z} {β β' : G.BinarySentence ⌜g⌝ ⌜g'⌝}
    {α α' : G.BinarySentence ⌜f⌝ ⌜f'⌝} (hβ : G.FreeRel β β') (hα : G.FreeRel α α') :
    G.FreeRel (.single (.hcomp β α)) (.single (.hcomp β' α')) :=
  fun B _ M κ => congrArg₂ sigmaCellHComp (hβ B M κ) (hα B M κ)

/-- `~` is closed under `⊗` (Def. A.4). -/
theorem _root_.ComplementaryLemmas.FreeBicategory.freeRel_tensor {G : MonoidalGeneratingDatum.{u}}
    {X Y X' Y' : BW G.trunc₁.gen₀} {f f' : G.trunc₁.BinarySentence X Y}
    {g g' : G.trunc₁.BinarySentence X' Y'} {u u' : G.BinarySentence ⌜f⌝ ⌜f'⌝}
    {v v' : G.BinarySentence ⌜g⌝ ⌜g'⌝} (hu : G.FreeRel u u') (hv : G.FreeRel v v') :
    G.FreeRel (.single (.tensor u v)) (.single (.tensor u' v')) :=
  fun B _ M κ => congrArg₂ (sigmaCellTensor M) (hu B M κ) (hv B M κ)

/-- The identity constraint `id_g` is a unit for concatenation: `id_g p ~ p`. -/
theorem freeRel_id_comp {G : MonoidalGeneratingDatum.{u}} {X Y : BW G.trunc₁.gen₀}
    {g : G.trunc₁.BinarySentence X Y} {s : Σ X Y : BW G.trunc₁.gen₀, G.trunc₁.BinarySentence X Y}
    (p : G.BinarySentence s ⌜g⌝) : G.FreeRel (.cons (.word (.sym (.id g))) p) p := by
  intro B _ M κ
  exact Category.comp_id _

/-- Non-instance: the generating 2-cell `ζ : id_X ⇒ id_X` is not identified with `id_{id_X}`. -/
theorem not_freeRel_gen_id :
    ¬ Gt.FreeRel (.single (.word (.gen PUnit.unit))) (.single (.word (.sym (.id idX)))) := by
  intro h
  have h' := congrArg (sigmaCellVal (a := pt) (b := pt) (f := SingleObj.star _)
    (g := SingleObj.star _)) (h Deloop M₀ κ₀)
  change (Equiv.swap true false : Equiv.Perm Bool) = 1 at h'
  exact absurd h' (by decide)

/-- The object `X` of `F(Gt)`. -/
def oX : Gt.FreeBicategory := ⟨.of PUnit.unit⟩

/-- The 1-cell `id_X` of `F(Gt)`. -/
def iX : oX ⟶ oX := idX

/-- The generating 2-cell `ζ : id_X ⇒ id_X` of `F(Gt)`. -/
def ζ₀ : iX ⟶ iX := MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gt)
  (.single (.word (.gen PUnit.unit)))

/-- Non-degeneracy of the bicategory `F(Gt)`: the generator `ζ` is not the identity 2-cell. -/
theorem gen_ne_id : ζ₀ ≠ 𝟙 iX := by
  intro h
  have h' := congrArg (fun θ => κ₀.map₂ (G := Gt) (f := idX) (g := idX) θ) h
  change (Equiv.swap true false : Equiv.Perm Bool) = 1 at h'
  exact absurd h' (by decide)

end Free

section Truncation

/-- The 1-truncation has no generating 2-cells. -/
theorem oneTruncation_gen₂_isEmpty (G : MonoidalGeneratingDatum.{u}) :
    IsEmpty G.oneTruncation.gen₂ :=
  ⟨fun ζ => PEmpty.elim ζ⟩

/-- An interpretation of `G'` is determined by its objects and 1-cells. -/
theorem oneTruncation_interpretation_ext {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {M : MonoidalBicategory B} {G : MonoidalGeneratingDatum.{u}}
    (κ κ' : MonoidalGeneratingDatum.Interpretation M G.oneTruncation) (h₀ : κ.obj = κ'.obj)
    (h₁ : κ.hom ≍ κ'.hom) : κ = κ' := by
  obtain ⟨o, m, n⟩ := κ
  obtain ⟨o', m', n'⟩ := κ'
  obtain rfl : o = o' := h₀
  obtain rfl : m = m' := eq_of_heq h₁
  obtain rfl : n = n' := funext fun ζ => PEmpty.elim ζ
  rfl

/-- Interpretations of `G'` are exactly the pairs (objects, 1-cells): `G'` adds no 2-cell data. -/
def interpretationOneTruncationEquiv {B : Type u₁} [Bicategory.{w₁, v₁} B]
    (M : MonoidalBicategory B) (G : MonoidalGeneratingDatum.{u}) :
    MonoidalGeneratingDatum.Interpretation M G.oneTruncation ≃
      Σ o : G.trunc₁.gen₀ → B, ∀ f : G.trunc₁.gen₁,
        G.trunc₁.evalObj M o (G.trunc₁.src f) ⟶ G.trunc₁.evalObj M o (G.trunc₁.tgt f) where
  toFun κ := ⟨κ.obj, κ.hom⟩
  invFun x := ⟨x.1, x.2, fun ζ => PEmpty.elim ζ⟩
  left_inv _ := oneTruncation_interpretation_ext _ _ rfl HEq.rfl
  right_inv _ := rfl

end Truncation

section Congruence

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] (M : MonoidalBicategory B)

/-- Degenerate case: the closure of the empty class of relations is equality. -/
theorem twoCellCongr_bot_iff {a b : B} {f g : a ⟶ b} (θ θ' : f ⟶ g) :
    M.TwoCellCongr (fun _ _ => False) θ θ' ↔ θ = θ' := by
  constructor
  · intro h
    induction h with
    | of h => exact h.elim
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
    | comp _ _ ih ih' => rw [ih, ih']
    | whiskerLeft _ _ ih => rw [ih]
    | whiskerRight _ _ ih => rw [ih]
    | tensorLeft _ _ ih => rw [ih]
    | tensorRight _ _ ih => rw [ih]
  · rintro rfl
    exact .refl _

/-- `c(R)` is closed under vertical composition of related pairs. -/
theorem twoCellCongr_comp_of_rel (R : TwoCellRel B) {a b : B} {f g h : a ⟶ b}
    {θ θ' : f ⟶ g} {η η' : g ⟶ h} (hθ : R θ θ') (hη : R η η') :
    M.TwoCellCongr R (θ ≫ η) (θ' ≫ η') :=
  .comp (.of hθ) (.of hη)

/-- `c(R)` is closed under `k ∗ (- ⊗ h)`. -/
theorem twoCellCongr_whisker_tensor (R : TwoCellRel B) {a b a' b' c : B} {f g : a ⟶ b}
    (h : a' ⟶ b') (k : c ⟶ M.tensorObj a a') {θ θ' : f ⟶ g} (hR : R θ θ') :
    M.TwoCellCongr R (k ◁ M.tensor.map₂ (show ((f, h) : (a, a') ⟶ (b, b')) ⟶ (g, h) from (θ, 𝟙 h)))
      (k ◁ M.tensor.map₂ (show ((f, h) : (a, a') ⟶ (b, b')) ⟶ (g, h) from (θ', 𝟙 h))) :=
  .whiskerLeft k (.tensorRight h (.of hR))

end Congruence

section Quotient

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] (M : MonoidalBicategory B)

/-- The quotient homomorphism identifies `R`-related 2-cells. -/
theorem quotientBy_map₂_eq_of_rel {R : TwoCellRel B} (Q : M.QuotientBy R) {a b : B}
    {f g : a ⟶ b} {θ θ' : f ⟶ g} (h : R θ θ') : Q.proj.map₂ θ = Q.proj.map₂ θ' :=
  (Q.map₂_eq_iff θ θ').2 (.of h)

/-- Degenerate case: a quotient by the empty class of relations is injective on 2-cells. -/
theorem quotientBy_bot_map₂_injective (Q : M.QuotientBy fun _ _ => False) {a b : B}
    (f g : a ⟶ b) : Function.Injective fun θ : f ⟶ g => Q.proj.map₂ θ :=
  fun θ θ' h => (twoCellCongr_bot_iff M θ θ').1 ((Q.map₂_eq_iff θ θ').1 h)

/-- `(id × id) ⋙ F = F ⋙ id` as pseudofunctors. -/
theorem prod_id_comp_eq (F : B × B ⥤ᵖ B) :
    ((StrictPseudofunctor.id B).prod (StrictPseudofunctor.id B).toPseudofunctor).comp F =
      F.comp (StrictPseudofunctor.id B).toPseudofunctor := by
  cases F with
  | mk P mapId mapComp =>
  simp only [Pseudofunctor.comp, Pseudofunctor.prod]
  congr 1
  · funext a
    ext
    show P.map₂ (𝟙 _) ≫ (mapId a).hom = (mapId a).hom ≫ 𝟙 _
    rw [P.map₂_id, Category.id_comp, Category.comp_id]
  · funext a b c f g
    ext
    show P.map₂ (𝟙 _) ≫ (mapComp f g).hom = (mapComp f g).hom ≫ 𝟙 _
    rw [P.map₂_id, Category.id_comp, Category.comp_id]

/-- Existence, degenerate case `R = ∅`: `M` itself with the identity strict homomorphism. -/
theorem nonempty_quotientBy_bot : Nonempty (M.QuotientBy fun _ _ => False) :=
  ⟨{ carrier := B
     monoidal := M
     proj := StrictPseudofunctor.id B
     obj_bijective := Function.bijective_id
     map_bijective _ _ := Function.bijective_id
     map₂_surjective _ _ := Function.surjective_id
     map₂_eq_iff θ θ' := (twoCellCongr_bot_iff M θ θ').symm
     tensor_comp := prod_id_comp_eq M.tensor
     unit_obj := rfl
     assocApp_map _ _ _ := HEq.rfl
     assocNat_map _ _ _ := HEq.rfl
     assocInvApp_map _ _ _ := HEq.rfl
     assocInvNat_map _ _ _ := HEq.rfl
     assocUnit_map _ _ _ := HEq.rfl
     assocCounit_map _ _ _ := HEq.rfl
     lApp_map _ := HEq.rfl
     lNat_map _ := HEq.rfl
     lInvApp_map _ := HEq.rfl
     lInvNat_map _ := HEq.rfl
     lUnit_map _ := HEq.rfl
     lCounit_map _ := HEq.rfl
     rApp_map _ := HEq.rfl
     rNat_map _ := HEq.rfl
     rInvApp_map _ := HEq.rfl
     rInvNat_map _ := HEq.rfl
     rUnit_map _ := HEq.rfl
     rCounit_map _ := HEq.rfl
     pentagonator_map _ _ _ _ := HEq.rfl
     leftApp_map _ _ := HEq.rfl
     middleApp_map _ _ := HEq.rfl
     rightApp_map _ _ := HEq.rfl }⟩

end Quotient

section Presentation

/-- Each relation of `R` holds in `F(G, R)`. -/
theorem presentation_mk_eq_of_rel (P : MonoidalPresentation.{u})
    {s t : Σ X Y : BW P.datum.trunc₁.gen₀, P.datum.trunc₁.BinarySentence X Y}
    {x y : P.datum.FreeTwoCell s t} (h : P.rel x y) :
    (Quot.mk _ x : P.FreeTwoCell s t) = Quot.mk _ y :=
  Quot.sound fun _ _ _ _ hκ => hκ x y h

/-- Degenerate case: with no relations, `F(G, ∅) = F(G)` on 2-cells. -/
theorem presentation_empty_mk_eq_iff (G : MonoidalGeneratingDatum.{u})
    {s t : Σ X Y : BW G.trunc₁.gen₀, G.trunc₁.BinarySentence X Y} (x y : G.FreeTwoCell s t) :
    (Quot.mk _ x : (MonoidalPresentation.mk G fun _ _ => False).FreeTwoCell s t) =
      Quot.mk _ y ↔ x = y := by
  constructor
  · intro h
    have hr := (Equivalence.eqvGen_iff ⟨fun _ _ _ _ _ _ => rfl,
      fun h B i M κ hκ => (@h B i M κ hκ).symm,
      fun h h' B i M κ hκ => (@h B i M κ hκ).trans (@h' B i M κ hκ)⟩).1 (Quot.eqvGen_exact h)
    induction x using Quot.ind
    induction y using Quot.ind
    exact Quot.sound fun B i M κ => @hr B i M κ fun _ _ h => h.elim
  · rintro rfl
    rfl

/-- Non-totality: in `F(Gt, ∅)` the generator `ζ` is not identified with `id_{id_X}`. -/
theorem not_rel_gen_id :
    ¬ (MonoidalPresentation.mk Gt fun _ _ => False).Rel
      (Quot.mk _ (.single (.word (.gen PUnit.unit))))
      (Quot.mk _ (.single (.word (.sym (.id idX))))) := by
  intro h
  exact not_freeRel_gen_id fun B _ M κ => h B M κ fun _ _ h => h.elim

end Presentation

namespace Prep

/-- The generating objects `L`, `R` of a dual pair. -/
inductive DualObj : Type
  | L
  | R

/-- The generating 1-cells of a dual pair: evaluation `e : L ⊗ R → I` and coevaluation
`c : I → R ⊗ L`. -/
inductive DualHom : Type
  | ev
  | coev

/-- The binary word `L`. -/
abbrev wL : FreeMonoidalCategory DualObj := .of .L

/-- The binary word `R`. -/
abbrev wR : FreeMonoidalCategory DualObj := .of .R

/-- The source of a generating 1-cell: `s(e) = L ⊗ R`, `s(c) = I`. -/
def dualSrc : DualHom → FreeMonoidalCategory DualObj
  | .ev => .tensor wL wR
  | .coev => .unit

/-- The target of a generating 1-cell: `t(e) = I`, `t(c) = R ⊗ L`. -/
def dualTgt : DualHom → FreeMonoidalCategory DualObj
  | .ev => .unit
  | .coev => .tensor wR wL

/-- The 1-truncated generating datum `(G₀, G₁)` of a dual pair: `G₀ = {L, R}`, `G₁ = {e, c}`. -/
def dualTrunc : MonoidalGeneratingDatum₁.{0} where
  gen₀ := DualObj
  gen₁ := DualHom
  src := dualSrc
  tgt := dualTgt

/-- The identity sentence `id_L`. -/
def idL : dualTrunc.BinarySentence wL wL := .word (.id _)

/-- The identity sentence `id_R`. -/
def idR : dualTrunc.BinarySentence wR wR := .word (.id _)

/-- The one-letter sentence `e : L ⊗ R → I`. -/
def evS : dualTrunc.BinarySentence (.tensor wL wR) .unit :=
  .word (MonoidalGeneratingDatum₁.BinaryWord.gen (G := dualTrunc) DualHom.ev)

/-- The one-letter sentence `c : I → R ⊗ L`. -/
def coevS : dualTrunc.BinarySentence .unit (.tensor wR wL) :=
  .word (MonoidalGeneratingDatum₁.BinaryWord.gen (G := dualTrunc) DualHom.coev)

/-- The source of the cusp `α` (Def. 2.3): `l_L ∘ (e ⊗ id_L) ∘ a•_{L,R,L} ∘ (id_L ⊗ c) ∘ r•_L`. -/
def zigzagL : dualTrunc.BinarySentence wL wL :=
  .comp (.word (.sym (.leftUnitor wL)))
    (.comp (.tensor evS idL)
      (.comp (.word (.symInv (.associator wL wR wL)))
        (.comp (.tensor idL coevS) (.word (.symInv (.rightUnitor wL))))))

/-- The source of the cusp `β` (Def. 2.3): `r_R ∘ (id_R ⊗ e) ∘ a_{R,L,R} ∘ (c ⊗ id_R) ∘ l•_R`. -/
def zigzagR : dualTrunc.BinarySentence wR wR :=
  .comp (.word (.sym (.rightUnitor wR)))
    (.comp (.tensor idR evS)
      (.comp (.word (.sym (.associator wR wL wR)))
        (.comp (.tensor coevS idR) (.word (.symInv (.leftUnitor wR))))))

/-- The generating 2-cells of a dual pair: the cusps `α`, `β` and their formal inverses. -/
inductive DualCell : Type
  | cuspL
  | cuspR
  | cuspLInv
  | cuspRInv

/-- The binary sentences `BS(G₁)` of the dual-pair datum, with their endpoints. -/
abbrev DualSentence : Type := Σ X Y : FreeMonoidalCategory DualObj, dualTrunc.BinarySentence X Y

/-- The source of a generating 2-cell. -/
def dualSrc₂ : DualCell → DualSentence
  | .cuspL => ⟨wL, wL, zigzagL⟩
  | .cuspR => ⟨wR, wR, zigzagR⟩
  | .cuspLInv => ⟨wL, wL, idL⟩
  | .cuspRInv => ⟨wR, wR, idR⟩

/-- The target of a generating 2-cell. -/
def dualTgt₂ : DualCell → DualSentence
  | .cuspL => ⟨wL, wL, idL⟩
  | .cuspR => ⟨wR, wR, idR⟩
  | .cuspLInv => ⟨wL, wL, zigzagL⟩
  | .cuspRInv => ⟨wR, wR, zigzagR⟩

/-- The free generating datum `G_d` of a dual pair: `G₀ = {L, R}`, `G₁ = {e, c}`,
`G₂ = {α, β, α⁻¹, β⁻¹}` (Pstrągowski, Def. 2.9). -/
def Gd : MonoidalGeneratingDatum.{0} where
  trunc₁ := dualTrunc
  gen₂ := DualCell
  src₂ := dualSrc₂
  tgt₂ := dualTgt₂
  src_src₂ ζ := by cases ζ <;> rfl
  tgt_src₂ ζ := by cases ζ <;> rfl

/-- The one-letter binary sentence in `G₂` of a generating 2-cell `ζ : s(ζ) ⇒ t(ζ)`. -/
def genS (ζ : DualCell) : Gd.BinarySentence (Gd.src₂ ζ) (Gd.tgt₂ ζ) :=
  .single (.word (MonoidalGeneratingDatum.BinaryWord.gen (G := Gd) ζ))

/-- The identity 2-cell sentence `id_f` of a 1-cell sentence `f`. -/
def idTwo {X Y : FreeMonoidalCategory DualObj} (f : dualTrunc.BinarySentence X Y) :
    Gd.BinarySentence ⟨X, Y, f⟩ ⟨X, Y, f⟩ :=
  .single (.word (.sym (MonoidalGeneratingDatum₁.ConstraintSymbol.id (G := dualTrunc) f)))

/-- The 2-cell of the Σ-category of hom-categories of `M₀` with value `p : Perm Bool`. -/
def cell (p : Equiv.Perm Bool) :=
  sigmaCellMk (a := pt) (b := pt) (f := SingleObj.star _) (g := SingleObj.star _) p

/-- The interpretation of `G_d` in `M₀` with `α, α⁻¹ ↦ swap`, `β, β⁻¹ ↦ 1`: a dual pair in `M₀`
(Pstrągowski, Def. 2.10; it satisfies `R_d`, `dualPairInterp_prepWitness_respects_dualRel`).
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def dualPairInterp_prepWitness : MonoidalGeneratingDatum.Interpretation M₀ Gd where
  obj _ := pt
  hom _ := SingleObj.star _
  hom₂ ζ := match ζ with
    | DualCell.cuspL => cell (Equiv.swap true false)
    | DualCell.cuspR => cell 1
    | DualCell.cuspLInv => cell (Equiv.swap true false)
    | DualCell.cuspRInv => cell 1

/-- The interpretation of `G_d` in `M₀` with `α ↦ swap` and `β, α⁻¹, β⁻¹ ↦ 1`. -/
def dualInterp : MonoidalGeneratingDatum.Interpretation M₀ Gd where
  obj _ := pt
  hom _ := SingleObj.star _
  hom₂ ζ := match ζ with
    | DualCell.cuspL => cell (Equiv.swap true false)
    | DualCell.cuspR => cell 1
    | DualCell.cuspLInv => cell 1
    | DualCell.cuspRInv => cell 1

/-- `swap ≠ 1` in `Perm Bool`. -/
theorem swap_ne_one : (Equiv.swap true false : Equiv.Perm Bool) ≠ 1 := by decide

/-- `swap * swap = 1` in `Perm Bool`. -/
theorem swap_mul_swap :
    (Equiv.swap true false : Equiv.Perm Bool) * Equiv.swap true false = 1 := by decide

/-- Non-degeneracy of `dualPairInterp_prepWitness`: it sends the cusp `α` to the swap, not to
the identity 2-cell. -/
theorem dualPairInterp_prepWitness_hom₂_cuspL_ne :
    dualPairInterp_prepWitness.hom₂ DualCell.cuspL ≠ cell 1 := by
  intro h
  have h' := congrArg sigmaCellVal h
  change (Equiv.swap true false : Equiv.Perm Bool) = 1 at h'
  exact swap_ne_one h'

/-- The object `L` of `F(G_d)`.
Catalogue: qt-def-free-bicategory-on-a-generating-datum-computad. -/
def objL_prepWitness : Gd.FreeBicategory := ⟨wL⟩

/-- The object `R` of `F(G_d)`. -/
def objR : Gd.FreeBicategory := ⟨wR⟩

/-- The 1-cell `id_L` of `F(G_d)`. -/
def homIdL : objL_prepWitness ⟶ objL_prepWitness := idL

/-- The 1-cell `zigzag_L : L → L` of `F(G_d)`. -/
def homZigzagL : objL_prepWitness ⟶ objL_prepWitness := zigzagL

/-- The generating 2-cell `α : zigzag_L ⇒ id_L` of `F(G_d)`. -/
def cuspL₂ : homZigzagL ⟶ homIdL :=
  MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd) (genS DualCell.cuspL)

/-- The generating 2-cell `α⁻¹ : id_L ⇒ zigzag_L` of `F(G_d)`. -/
def cuspLInv₂ : homIdL ⟶ homZigzagL :=
  MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd) (genS DualCell.cuspLInv)

/-- `F(G_d)` is not thin: `α ∘ α⁻¹ : id_L ⇒ id_L` is not the identity 2-cell. -/
theorem cuspL_vcomp_cuspLInv_ne_id : cuspLInv₂ ≫ cuspL₂ ≠ 𝟙 homIdL := by
  intro h
  have h' := congrArg (fun θ => dualInterp.map₂ (G := Gd) (f := idL) (g := idL) θ) h
  change (Equiv.swap true false : Equiv.Perm Bool) = 1 at h'
  exact absurd h' swap_ne_one

/-- The two objects `L`, `R` of `F(G_d)` are distinct. -/
theorem objL_prepWitness_ne_objR : objL_prepWitness ≠ objR := by
  intro h
  cases h

/-- The class of relations `R_d` on the 2-cells of `F(G_d)`: `α, α⁻¹` and `β, β⁻¹` are inverse
to each other (Pstrągowski, Def. 2.9). -/
inductive DualRel : {s t : DualSentence} → Gd.FreeTwoCell s t → Gd.FreeTwoCell s t → Prop
  | cuspL_inv : DualRel
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd)
        ((genS DualCell.cuspLInv).vcomp (genS DualCell.cuspL)))
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd) (idTwo zigzagL))
  | inv_cuspL : DualRel
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd)
        ((genS DualCell.cuspL).vcomp (genS DualCell.cuspLInv)))
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd) (idTwo idL))
  | cuspR_inv : DualRel
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd)
        ((genS DualCell.cuspRInv).vcomp (genS DualCell.cuspR)))
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd) (idTwo zigzagR))
  | inv_cuspR : DualRel
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd)
        ((genS DualCell.cuspR).vcomp (genS DualCell.cuspRInv)))
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd) (idTwo idR))

/-- The presentation `(G_d, R_d)`: `F(G_d, R_d)` is the free monoidal bicategory on a dual pair
(Pstrągowski, Def. 2.9).
Catalogue: qt-def-presentation-of-a-monoidal-bicategory-by-generators-and-rela. -/
def dualPresentation_prepWitness : MonoidalPresentation.{0} where
  datum := Gd
  rel x y := DualRel x y

/-- In `F(G_d, R_d)` the cusp `α` is invertible: `α⁻¹ ∘ α ~ id_{zigzag_L}`. -/
theorem dualPresentation_prepWitness_rel_cuspL_inv :
    dualPresentation_prepWitness.Rel
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd)
        ((genS DualCell.cuspLInv).vcomp (genS DualCell.cuspL)))
      (MonoidalGeneratingDatum.FreeTwoCell.mk (G := Gd) (idTwo zigzagL)) :=
  fun _ _ _ _ hκ => hκ _ _ DualRel.cuspL_inv

/-- `dualPairInterp_prepWitness` satisfies the relations `R_d`: it is a dual pair in `M₀`. -/
theorem dualPairInterp_prepWitness_respects_dualRel {s t : DualSentence}
    (x y : Gd.FreeTwoCell s t) (h : DualRel x y) :
    dualPairInterp_prepWitness.evalFree x = dualPairInterp_prepWitness.evalFree y := by
  cases h with
  | cuspL_inv => exact congrArg cell swap_mul_swap
  | inv_cuspL => exact congrArg cell swap_mul_swap
  | cuspR_inv => exact congrArg cell (one_mul (1 : Equiv.Perm Bool))
  | inv_cuspR => exact congrArg cell (one_mul (1 : Equiv.Perm Bool))

/-- The group `ℤ/2 × ℤ/2 = Perm Bool × Perm Bool` of 2-cells of the second carrier. -/
abbrev PB2 : Type := Equiv.Perm Bool × Equiv.Perm Bool

/-- `Perm Bool × Perm Bool` is commutative. -/
theorem pb2_mul_comm (a b : PB2) : a * b = b * a :=
  Prod.ext (permBool_mul_comm _ _) (permBool_mul_comm _ _)

/-- The double delooping of `Perm Bool × Perm Bool`: one object, one 1-cell, 2-cells `PB2`. -/
def Deloop₂ : Type := Unit

/-- Its object. -/
def pt₂ : Deloop₂ := ()

instance : Bicategory.{0, 0} Deloop₂ where
  Hom _ _ := SingleObj PB2
  id _ := SingleObj.star _
  comp _ _ := SingleObj.star _
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; exact pb2_mul_comm _ _
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- The tensor `(η, θ) ↦ ηθ` of `Deloop₂`. -/
def T₂ : Deloop₂ × Deloop₂ ⥤ᵖ Deloop₂ where
  obj _ := pt₂
  map _ := SingleObj.star _
  map₂ η := (show PB2 from η.1) * (show PB2 from η.2)
  map₂_id _ := rfl
  map₂_comp η θ := congrArg
    (fun x => (show PB2 from θ.1) * x * (show PB2 from η.2)) (pb2_mul_comm η.1 θ.2)
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

/-- The strong transformation with identity components and cells between pseudofunctors into
`Deloop₂` with the same values on 2-cells and constraints. -/
def trivTrans₂ {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ Deloop₂)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : PB2) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : PB2) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : PB2) = (G.mapComp f g).hom) :
    Pseudofunctor.StrongTrans F G where
  app _ := SingleObj.star _
  naturality _ := Iso.refl _
  naturality_naturality η := h₂ η
  naturality_id a := (hI a).symm
  naturality_comp f g := (hC f g).symm

/-- The adjoint equivalence built from `trivTrans₂`. -/
def trivEquiv₂ {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ Deloop₂)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : PB2) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : PB2) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : PB2) = (G.mapComp f g).hom) :
    Bicategory.Equivalence F G :=
  Equivalence.mkOfAdjointifyCounit (f := trivTrans₂ F G h₂ hI hC)
    (g := trivTrans₂ G F (fun η => (h₂ η).symm) (fun a => (hI a).symm) fun f g => (hC f g).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)

/-- Tensor and associator of `Deloop₂`. -/
def S₂ : TensorAssociator Deloop₂ :=
  ⟨T₂, trivEquiv₂ _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

/-- Unit and unitors of `Deloop₂`. -/
def U₂ : TensorUnit S₂ :=
  ⟨pt₂, trivEquiv₂ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl),
    trivEquiv₂ _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

/-- The invertible 2-cell of `Deloop₂` with value `p`. -/
def isoOf₂ {a b : Deloop₂} {x y : a ⟶ b} (p : PB2) : x ≅ y :=
  ⟨p, (show PB2 from p⁻¹), inv_mul_cancel p, mul_inv_cancel p⟩

/-- The identity pentagonator of `Deloop₂`. -/
def pent₂ : Pentagonator S₂ := ⟨fun _ _ _ _ => isoOf₂ 1, fun _ _ _ _ => rfl⟩

/-- The identity 2-unitors of `Deloop₂`. -/
def ν₂ : TwoUnitors U₂ :=
  ⟨fun _ _ => isoOf₂ 1, fun _ _ => rfl, fun _ _ => isoOf₂ 1, fun _ _ => rfl, fun _ _ => isoOf₂ 1,
    fun _ _ => rfl⟩

/-- The monoidal bicategory `Deloop₂`: the double delooping of `ℤ/2 × ℤ/2` with identity
structure cells. -/
def M₂ : MonoidalBicategory Deloop₂ where
  toTensorAssociator := S₂
  pentagonator := pent₂
  associahedron := fun _ _ _ _ _ => rfl
  tensorUnit := U₂
  twoUnitors := ν₂
  unitPrism₂ := fun _ _ _ => rfl
  unitPrism₃ := fun _ _ _ => rfl

/-- The value in `PB2` of a 2-cell of `Deloop₂`. -/
def val₂ {a b : Deloop₂} {x y : a ⟶ b} (η : x ⟶ y) : PB2 := η

/-- The quotient homomorphism `π : Deloop₂ → Deloop`: the first coordinate on 2-cells. -/
def proj₂ : StrictPseudofunctor Deloop₂ Deloop where
  obj _ := pt
  map _ := SingleObj.star _
  map₂ η := (val₂ η).1
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl
  map_id _ := rfl
  mapId_eq_eqToIso _ := rfl
  map_comp _ _ := rfl
  mapComp_eq_eqToIso _ _ := rfl

/-- The class of relations: two parallel 2-cells of `Deloop₂` are related when their first
coordinates agree. -/
def fstRel : TwoCellRel Deloop₂ := fun θ θ' => (val₂ θ).1 = (val₂ θ').1

/-- The closure `c(R)` of `fstRel` preserves equality of first coordinates. -/
theorem fst_eq_of_twoCellCongr {a b : Deloop₂} {f g : a ⟶ b} {θ θ' : f ⟶ g}
    (h : M₂.TwoCellCongr fstRel θ θ') : (val₂ θ).1 = (val₂ θ').1 := by
  induction h with
  | of h => exact h
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp _ _ ih ih' => exact congrArg₂ (· * ·) ih' ih
  | whiskerLeft _ _ ih => exact ih
  | whiskerRight _ _ ih => exact ih
  | tensorLeft _ _ ih => exact congrArg (1 * ·) ih
  | tensorRight _ _ ih => exact congrArg (· * 1) ih

/-- `c(fstRel)` relates exactly the 2-cells with the same first coordinate. -/
theorem twoCellCongr_fstRel_iff {a b : Deloop₂} {f g : a ⟶ b} (θ θ' : f ⟶ g) :
    M₂.TwoCellCongr fstRel θ θ' ↔ (val₂ θ).1 = (val₂ θ').1 :=
  ⟨fst_eq_of_twoCellCongr, fun h => .of h⟩

/-- `(π × π) ⋙ ⊗ = ⊗ ⋙ π`: both sides send `(η, θ)` to `η.1 θ.1`. -/
theorem prod_proj_comp_tensor :
    (proj₂.toPseudofunctor.prod proj₂.toPseudofunctor).comp M₀.tensor =
      M₂.tensor.comp proj₂.toPseudofunctor :=
  rfl

/-- The quotient `Deloop₂/fstRel`: the double delooping `M₀` of `ℤ/2`, with `π` the first
coordinate on 2-cells (Pstrągowski, Def. A.6); a proper quotient (`cell₂_ne`).
Catalogue: qt-def-quotient-bicategory-by-a-congruence. -/
def quotientDeloop_prepWitness : M₂.QuotientBy fstRel where
  carrier := Deloop
  monoidal := M₀
  proj := proj₂
  obj_bijective := ⟨fun _ _ _ => rfl, fun x => ⟨x, rfl⟩⟩
  map_bijective _ _ := ⟨fun _ _ _ => rfl, fun _ => ⟨SingleObj.star _, rfl⟩⟩
  map₂_surjective _ _ θ := ⟨(show PB2 from (θ, 1)), rfl⟩
  map₂_eq_iff θ θ' := (twoCellCongr_fstRel_iff θ θ').symm
  tensor_comp := prod_proj_comp_tensor
  unit_obj := rfl
  assocApp_map _ _ _ := HEq.rfl
  assocNat_map _ _ _ := HEq.rfl
  assocInvApp_map _ _ _ := HEq.rfl
  assocInvNat_map _ _ _ := HEq.rfl
  assocUnit_map _ _ _ := HEq.rfl
  assocCounit_map _ _ _ := HEq.rfl
  lApp_map _ := HEq.rfl
  lNat_map _ := HEq.rfl
  lInvApp_map _ := HEq.rfl
  lInvNat_map _ := HEq.rfl
  lUnit_map _ := HEq.rfl
  lCounit_map _ := HEq.rfl
  rApp_map _ := HEq.rfl
  rNat_map _ := HEq.rfl
  rInvApp_map _ := HEq.rfl
  rInvNat_map _ := HEq.rfl
  rUnit_map _ := HEq.rfl
  rCounit_map _ := HEq.rfl
  pentagonator_map _ _ _ _ := HEq.rfl
  leftApp_map _ _ := HEq.rfl
  middleApp_map _ _ := HEq.rfl
  rightApp_map _ _ := HEq.rfl

/-- The 2-cell of `Deloop₂` with value `p`, between the identity 1-cells. -/
def cell₂ (p : PB2) : (𝟙 pt₂ : pt₂ ⟶ pt₂) ⟶ 𝟙 pt₂ := p

/-- The quotient is proper: `(1, swap)` and `(1, 1)` are distinct 2-cells of `Deloop₂`. -/
theorem cell₂_ne : cell₂ (1, Equiv.swap true false) ≠ cell₂ (1, 1) := by
  intro h
  have h' := congrArg (fun θ : PB2 => θ.2) h
  change (Equiv.swap true false : Equiv.Perm Bool) = 1 at h'
  exact absurd h' swap_ne_one

/-- `π` identifies `(1, swap)` with `(1, 1)`. -/
theorem quotientDeloop_prepWitness_proj_map₂_eq :
    quotientDeloop_prepWitness.proj.map₂ (cell₂ (1, Equiv.swap true false)) =
      quotientDeloop_prepWitness.proj.map₂ (cell₂ (1, 1)) :=
  rfl

/-- `π` does not identify `(swap, 1)` with `(1, 1)`: the quotient is not thin. -/
theorem quotientDeloop_prepWitness_proj_map₂_ne :
    quotientDeloop_prepWitness.proj.map₂ (cell₂ (Equiv.swap true false, 1)) ≠
      quotientDeloop_prepWitness.proj.map₂ (cell₂ (1, 1)) := by
  intro h
  change (Equiv.swap true false : Equiv.Perm Bool) = 1 at h
  exact absurd h swap_ne_one

end Prep

end CategoryTheory.Bicategory.FreeSanity

namespace ComplementaryLemmas.FreeBicategory

variable {G : MonoidalGeneratingDatum.{u}} {X Y : G.FreeBicategory} (x : G.trunc₁.Symbol X.as Y.as)

/-- The 1-cell of `F(G)` named by a symbol `x` of Table 3. -/
def symHom : X ⟶ Y := MonoidalGeneratingDatum₁.BinarySentence.word (.sym x)

/-- The 1-cell `x•` of `F(G)`. -/
def symInvHom : Y ⟶ X := MonoidalGeneratingDatum₁.BinarySentence.word (.symInv x)

/-- `μ_x` is an invertible 2-cell of `F(G)`. -/
def unitIso : 𝟙 X ≅ symHom x ≫ symInvHom x where
  hom := MonoidalGeneratingDatum.FreeTwoCell.mk (.single (.word (.unit x)))
  inv := MonoidalGeneratingDatum.FreeTwoCell.mk (.single (.word (.unitInv x)))
  hom_inv_id := Quot.sound fun _ _ M κ =>
    (sigmaCellIso (G.trunc₁.evalSymbol M κ.obj x).unit).hom_inv_id
  inv_hom_id := Quot.sound fun _ _ M κ =>
    (sigmaCellIso (G.trunc₁.evalSymbol M κ.obj x).unit).inv_hom_id

/-- `ε_x` is an invertible 2-cell of `F(G)`. -/
def counitIso : symInvHom x ≫ symHom x ≅ 𝟙 Y where
  hom := MonoidalGeneratingDatum.FreeTwoCell.mk (.single (.word (.counit x)))
  inv := MonoidalGeneratingDatum.FreeTwoCell.mk (.single (.word (.counitInv x)))
  hom_inv_id := Quot.sound fun _ _ M κ =>
    (sigmaCellIso (G.trunc₁.evalSymbol M κ.obj x).counit).hom_inv_id
  inv_hom_id := Quot.sound fun _ _ M κ =>
    (sigmaCellIso (G.trunc₁.evalSymbol M κ.obj x).counit).inv_hom_id

/-- In `F(G)` the unit and associativity constraints are equivalences: a symbol `x : X → Y` of
Table 3 is one, with inverse `x•`. -/
theorem exists_equivalence_hom_eq : ∃ e : Bicategory.Equivalence X Y,
    e.hom = symHom x ∧ e.inv = symInvHom x :=
  ⟨Equivalence.mkOfAdjointifyCounit (unitIso x) (counitIso x), rfl, rfl⟩

/-- `F(G, R)` has the 2-cells `x• ∘ x ⇒ id` and `id ⇒ x ∘ x•` as well, whatever `R` is. -/
theorem nonempty_presentation_freeTwoCell (P : MonoidalPresentation.{u})
    {X Y : FreeMonoidalCategory P.datum.trunc₁.gen₀} (x : P.datum.trunc₁.Symbol X Y) :
    Nonempty (P.FreeTwoCell ⟨_, _, .comp (.word (.symInv x)) (.word (.sym x))⟩
      ⟨_, _, .word (.id X)⟩) ∧
      Nonempty (P.FreeTwoCell ⟨_, _, .word (.id Y)⟩
        ⟨_, _, .comp (.word (.sym x)) (.word (.symInv x))⟩) :=
  ⟨⟨Quot.mk _ (.mk (.single (.word (.unitInv x))))⟩,
    ⟨Quot.mk _ (.mk (.single (.word (.counitInv x))))⟩⟩

/-- In `F(G, R)` the 2-cell `x• ∘ x ⇒ id` is inverse to `μ_x`, and `id ⇒ x ∘ x•` to `ε_x`. -/
theorem presentation_rel_unitInv_counitInv (P : MonoidalPresentation.{u})
    {X Y : P.datum.FreeBicategory} (x : P.datum.trunc₁.Symbol X.as Y.as) :
    (P.Rel ((unitIso x).hom ≫ (unitIso x).inv) (𝟙 (𝟙 X)) ∧
      P.Rel ((unitIso x).inv ≫ (unitIso x).hom) (𝟙 (symHom x ≫ symInvHom x))) ∧
    (P.Rel ((counitIso x).hom ≫ (counitIso x).inv) (𝟙 (symInvHom x ≫ symHom x)) ∧
      P.Rel ((counitIso x).inv ≫ (counitIso x).hom) (𝟙 (𝟙 Y))) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> intro B _ M κ _ <;> simp only [Iso.hom_inv_id, Iso.inv_hom_id]

end ComplementaryLemmas.FreeBicategory

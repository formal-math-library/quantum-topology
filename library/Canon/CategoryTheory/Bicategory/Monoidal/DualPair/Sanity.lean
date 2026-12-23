import Canon.CategoryTheory.Bicategory.Monoidal.DualPair
import Canon.Lemmas.Bicategory.DiscDeloop
import Canon.Lemmas.Bicategory.DoubleDeloopMonoidal
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.SingleObj

namespace CategoryTheory.Bicategory.DualPairSanity

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

universe u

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

/-- The strong transformation with identity components and cells. -/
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

/-- The monoidal bicategory on the delooping of `ℤ/2` with identity structure cells. -/
def deloopMB : MonoidalBicategory Deloop where
  toTensorAssociator := S₀
  pentagonator := ⟨fun _ _ _ _ => Iso.refl _, fun _ _ _ _ => rfl⟩
  associahedron _ _ _ _ _ := rfl
  tensorUnit := U₀
  twoUnitors := ⟨fun _ _ => Iso.refl _, fun _ _ => rfl, fun _ _ => Iso.refl _, fun _ _ => rfl,
    fun _ _ => Iso.refl _, fun _ _ => rfl⟩
  unitPrism₂ _ _ _ := rfl
  unitPrism₃ _ _ _ := rfl

/-- The value in `Perm Bool` of a 2-cell of `Deloop`. -/
def v {a b : Deloop} {x y : a ⟶ b} (η : x ⟶ y) : Equiv.Perm Bool := η

/-- The swap, a non-identity 2-cell. -/
abbrev sw : Equiv.Perm Bool := Equiv.swap false true

/-- The invertible 2-cell with value `p`. -/
def isoOf {a b : Deloop} {x y : a ⟶ b} (p : Equiv.Perm Bool) : x ≅ y :=
  ⟨p, (show Equiv.Perm Bool from p⁻¹), inv_mul_cancel p, mul_inv_cancel p⟩

/-- The dual pair `(pt, pt, ⋆, ⋆, α, β)` of the test model with cusp values `α = a`, `β = b`. -/
def pairOf (a b : Equiv.Perm Bool) : deloopMB.DualPair :=
  ⟨pt, pt, SingleObj.star _, SingleObj.star _, isoOf a, isoOf b⟩

/-- The interpretation of `G_d` in the test model with `α, α⁻¹, β, β⁻¹ ↦ a, a', b, b'`. -/
def interpOf (a a' b b' : Equiv.Perm Bool) :
    MonoidalGeneratingDatum.Interpretation deloopMB dualPairDatum.{0} where
  obj _ := pt
  hom _ := SingleObj.star _
  hom₂
    | .cuspLeft => sigmaCellMk (show Equiv.Perm Bool from a)
    | .cuspLeftInv => sigmaCellMk (show Equiv.Perm Bool from a')
    | .cuspRight => sigmaCellMk (show Equiv.Perm Bool from b)
    | .cuspRightInv => sigmaCellMk (show Equiv.Perm Bool from b')

/-- In the delooping of `ℤ/2` every pair of permutations `(a, b)` is the pair of cusp
isomorphisms of a dual pair `(pt, pt, ⋆, ⋆, a, b)`: catches a dual pair carrying conditions that
fail in this model (`α = β`, or the Swallowtail identities built into `DualPair`). It does not
test the triangle equalities on the nose, which hold in this model.
Catalogue: qt-def-dual-pair. -/
theorem exists_dualPair_deloop (a b : Equiv.Perm Bool) :
    ∃ P : deloopMB.DualPair, v P.cuspLeft.hom = a ∧ v P.cuspRight.hom = b :=
  ⟨⟨pt, pt, SingleObj.star _, SingleObj.star _, isoOf a, isoOf b⟩, rfl, rfl⟩

/-- The Swallowtail composite (E) of `(pt, pt, ⋆, ⋆, a, b)` is `α⁻¹ β = a⁻¹ b`: catches a
composite (E) that omits the cusp cells `α⁻¹ ⊗ R`, `L ⊗ β`. Catalogue: qt-def-coherent-dual-pair. -/
theorem swallowtailEv_pairOf (a b : Equiv.Perm Bool) :
    v (pairOf a b).swallowtailEv.hom = a⁻¹ * b := by
  revert a b; decide +kernel

/-- The Swallowtail composite (C) of `(pt, pt, ⋆, ⋆, a, b)` is `β⁻¹ α = b⁻¹ a`: catches a
composite (C) that omits the cusp cells `β⁻¹ ⊗ L`, `R ⊗ α`. Catalogue: qt-def-coherent-dual-pair. -/
theorem swallowtailCoev_pairOf (a b : Equiv.Perm Bool) :
    v (pairOf a b).swallowtailCoev.hom = b⁻¹ * a := by
  revert a b; decide +kernel

/-- `(pt, pt, ⋆, ⋆, a, b)` is coherent iff `a = b`: catches a coherence condition that
holds for every dual pair (invertibility of the Swallowtail composites instead of their being
identities). Catalogue: qt-def-coherent-dual-pair. -/
theorem isCoherent_pairOf_iff (a b : Equiv.Perm Bool) : (pairOf a b).IsCoherent ↔ a = b := by
  constructor
  · intro h
    have h1 : a⁻¹ * b = 1 :=
      (swallowtailEv_pairOf a b).symm.trans (congrArg v h.swallowtailEv_hom)
    exact inv_mul_eq_one.mp h1
  · rintro rfl
    have hE := (swallowtailEv_pairOf a a).trans (inv_mul_cancel a)
    have hC := (swallowtailCoev_pairOf a a).trans (inv_mul_cancel a)
    exact ⟨hE, hC⟩

/-- Characterisation: in any `M`, a dual pair is coherent iff *both* Swallowtail composites, (E)
of `e` and (C) of `c`, are identities, as Def. 2.6 states: catches a coherence condition that
drops (C) (or (E)), or that asks for anything beyond the two identities.
Catalogue: qt-def-coherent-dual-pair. -/
theorem isCoherent_iff {B : Type*} [Bicategory B] {M : MonoidalBicategory B} (P : M.DualPair) :
    P.IsCoherent ↔ P.swallowtailEv.hom = 𝟙 P.ev ∧ P.swallowtailCoev.hom = 𝟙 P.coev :=
  ⟨fun h => ⟨h.swallowtailEv_hom, h.swallowtailCoev_hom⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Non-instance: the dual pair with `α = 1`, `β = swap` is not coherent: catches a vacuous
coherence condition. Catalogue: qt-def-coherent-dual-pair. -/
theorem not_isCoherent_pairOf_one_sw : ¬ (pairOf 1 sw).IsCoherent := fun h =>
  absurd ((isCoherent_pairOf_iff 1 sw).1 h) (by decide)

/-- `α⁻¹`, `β⁻¹` have the boundaries of `α`, `β` reversed: catches inverse generators with the
same direction as `α`, `β`.
Catalogue: qt-def-free-generating-datum-for-a-coherent-dual-pair-f-d-f-c-d. -/
theorem dualPairDatum_inv_boundaries :
    dualPairDatum.{u}.src₂ .cuspLeftInv = dualPairDatum.tgt₂ .cuspLeft ∧
      dualPairDatum.{u}.tgt₂ .cuspLeftInv = dualPairDatum.src₂ .cuspLeft ∧
      dualPairDatum.{u}.src₂ .cuspRightInv = dualPairDatum.tgt₂ .cuspRight ∧
      dualPairDatum.{u}.tgt₂ .cuspRightInv = dualPairDatum.src₂ .cuspRight :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The two generating 1-cells of `G_d` have the boundaries of an evaluation and a coevaluation:
`e` runs from `L ⊗ R` to the unit and `c` from the unit to `R ⊗ L`, with the factors in this
order. -/
theorem dualPairDatum₁_boundaries :
    dualPairDatum₁.{u}.src DualPairGenHom.ev =
        .tensor (FreeMonoidalCategory.of DualPairGenObj.left)
          (FreeMonoidalCategory.of DualPairGenObj.right) ∧
      dualPairDatum₁.{u}.tgt DualPairGenHom.ev = .unit ∧
      dualPairDatum₁.{u}.src DualPairGenHom.coev = .unit ∧
      dualPairDatum₁.{u}.tgt DualPairGenHom.coev =
        .tensor (FreeMonoidalCategory.of DualPairGenObj.right)
          (FreeMonoidalCategory.of DualPairGenObj.left) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Agreement: the binary sentences that are the sources of `α`, `β` in `G_d` evaluate, under the
interpretation named by a dual pair, to the composites `leftCuspPath`, `rightCuspPath` of Def. 2.3:
catches a sentence that is not the cusp composite. Catalogue:
qt-def-free-generating-datum-for-a-coherent-dual-pair-f-d-f-c-d. -/
theorem evalSentence_cuspSentences {B : Type*} [Bicategory B] {M : MonoidalBicategory B}
    (P : M.DualPair) :
    MonoidalGeneratingDatum₁.evalSentence M dualPairDatum₁.{u} P.interpretation.obj
        P.interpretation.hom leftCuspSentence = M.leftCuspPath P.ev P.coev ∧
      MonoidalGeneratingDatum₁.evalSentence M dualPairDatum₁.{u} P.interpretation.obj
        P.interpretation.hom rightCuspSentence = M.rightCuspPath P.ev P.coev :=
  ⟨rfl, rfl⟩

/-- Every dual pair satisfies `R_d`: its interpretation identifies `α⁻¹ α`, `α α⁻¹`, `β⁻¹ β`,
`β β⁻¹` with identities.
Catalogue: qt-def-free-generating-datum-for-a-coherent-dual-pair-f-d-f-c-d. -/
theorem evalFree_eq_of_dualPairRel {B : Type u} [Bicategory.{u, u} B] {M : MonoidalBicategory B}
    (P : M.DualPair) {s t} {x y : dualPairDatum.{u}.FreeTwoCell s t} (h : DualPairRel x y) :
    P.interpretation.evalFree x = P.interpretation.evalFree y := by
  cases h
  · exact congrArg sigmaCellMk P.cuspLeft.hom_inv_id
  · exact congrArg sigmaCellMk P.cuspLeft.inv_hom_id
  · exact congrArg sigmaCellMk P.cuspRight.hom_inv_id
  · exact congrArg sigmaCellMk P.cuspRight.inv_hom_id

/-- In the test model, the interpretation `α, α⁻¹, β, β⁻¹ ↦ a, a', b, b'` is an object of
`DualPair(M) = M(G_d, R_d)` iff `a' = a⁻¹` and `b' = b⁻¹`: catches `R_d` missing the relations for
`α` or for `β` (or all of them). Catalogue:
qt-def-free-generating-datum-for-a-coherent-dual-pair-f-d-f-c-d. -/
theorem exists_dualPairShape_interpOf_iff (a a' b b' : Equiv.Perm Bool) :
    (∃ S : deloopMB.DualPairShape, S.toInterpretation = interpOf a a' b b') ↔
      a' = a⁻¹ ∧ b' = b⁻¹ := by
  constructor
  · rintro ⟨S, hS⟩
    have h1 := S.map_rel _ _ DualPairRel.cuspLeft_hom_inv
    have h2 := S.map_rel _ _ DualPairRel.cuspRight_hom_inv
    rw [hS] at h1 h2
    have e1 : a' * a = 1 := congrArg sigmaCellVal h1
    have e2 : b' * b = 1 := congrArg sigmaCellVal h2
    exact ⟨eq_inv_of_mul_eq_one_left e1, eq_inv_of_mul_eq_one_left e2⟩
  · rintro ⟨rfl, rfl⟩
    have key : ∀ {s t} (x y : dualPairDatum.{0}.FreeTwoCell s t), DualPairRel x y →
        (interpOf a a⁻¹ b b⁻¹).evalFree x = (interpOf a a⁻¹ b b⁻¹).evalFree y := by
      intro s t x y h
      cases h <;> refine congrArg sigmaCellMk ?_
      · exact inv_mul_cancel a
      · exact mul_inv_cancel a
      · exact inv_mul_cancel b
      · exact mul_inv_cancel b
    exact ⟨⟨⟨interpOf a a⁻¹ b b⁻¹⟩, fun _ _ h => key _ _ h⟩, rfl⟩

/-- Every dual pair is an object of `DualPair(M)`: catches `DualPair(M)` built on a presentation
with relations beyond `R_d` (e.g. the Swallowtail identities). Stated for `M` in the universes
of the generators (`Type`, `Bicategory.{0, 0}`), where `evalFree` is defined. Catalogue:
qt-def-bicategory-of-dual-pairs. -/
theorem exists_dualPairShape {B : Type} [Bicategory.{0, 0} B] (M : MonoidalBicategory B)
    (P : M.DualPair) : ∃ S : M.DualPairShape, S.toInterpretation = P.interpretation :=
  ⟨⟨⟨P.interpretation⟩, fun _ _ h => evalFree_eq_of_dualPairRel P h⟩, rfl⟩

/-- The dual pair `(pt, pt, ⋆, ⋆, swap, swap)` of the test model: both cusp isomorphisms are the
non-identity permutation `swap`. Catalogue: qt-def-dual-pair. -/
def swapPair : deloopMB.DualPair := pairOf sw sw

/-- `swapPair` has non-identity cusp isomorphisms. Catalogue: qt-def-dual-pair. -/
theorem swapPair_cuspLeft_ne_one : v swapPair.cuspLeft.hom ≠ 1 := by
  change sw ≠ 1; decide

/-- `swapPair` is coherent: `α = β = swap`, so both Swallowtail composites are `swap⁻¹ swap = 1`.
Catalogue: qt-def-coherent-dual-pair. -/
theorem swapPair_isCoherent : swapPair.IsCoherent := (isCoherent_pairOf_iff sw sw).2 rfl

/-- An automorphism is the identity iff its inverse is. -/
theorem hom_eq_id_iff_inv_eq_id {C : Type*} [Category C] {X : C} (φ : X ≅ X) :
    φ.hom = 𝟙 X ↔ φ.inv = 𝟙 X :=
  ⟨fun h => by simpa [h] using φ.hom_inv_id, fun h => by simpa [h] using φ.hom_inv_id⟩

/-- The 3-cycle `i ↦ i + 1` of `Fin 3`. -/
def cyc3 : Equiv.Perm (Fin 3) where
  toFun i := i + 1
  invFun i := i - 1
  left_inv i := by revert i; decide
  right_inv i := by revert i; decide

/-- The permutations of `Fin 3` that commute with `cyc3`: a cyclic group of order three, in
which no element but `1` is its own inverse. -/
def C₃ : Type := {σ : Equiv.Perm (Fin 3) // σ * cyc3 = cyc3 * σ}

/-- Equality in `C₃` is decidable. -/
scoped instance : DecidableEq C₃ :=
  inferInstanceAs (DecidableEq {σ : Equiv.Perm (Fin 3) // σ * cyc3 = cyc3 * σ})

/-- `C₃` is finite. -/
scoped instance : Fintype C₃ :=
  inferInstanceAs (Fintype {σ : Equiv.Perm (Fin 3) // σ * cyc3 = cyc3 * σ})

/-- The group structure of `C₃`, that of `Perm (Fin 3)`. -/
scoped instance : Group C₃ where
  mul a b := ⟨a.1 * b.1, by rw [mul_assoc, b.2, ← mul_assoc, a.2, mul_assoc]⟩
  one := ⟨1, by rw [one_mul, mul_one]⟩
  inv a := ⟨a.1⁻¹, by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, a.2, mul_assoc, mul_inv_cancel, mul_one]⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel a.1)

/-- `C₃` is commutative. -/
theorem c3_mul_comm (a b : C₃) : a * b = b * a := by
  revert a b; decide +kernel

/-- A generator of `C₃`. -/
def g₃ : C₃ := ⟨cyc3, rfl⟩

/-- The generator of `C₃` is not its own inverse. -/
theorem g₃_inv_ne : g₃⁻¹ ≠ g₃ := by decide +kernel

/-- The delooping of `C₃`. -/
def Deloop₃ : Type := Unit

/-- Its object. -/
def pt₃ : Deloop₃ := ()

/-- The delooping of `C₃` as a bicategory: one object, one 1-cell, 2-cells `C₃`. -/
scoped instance : Bicategory.{0, 0} Deloop₃ where
  Hom _ _ := SingleObj C₃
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
  whisker_exchange := by intros; exact c3_mul_comm _ _
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- The tensor `(η, θ) ↦ ηθ` of the delooping of `C₃`. -/
def T₃ : Deloop₃ × Deloop₃ ⥤ᵖ Deloop₃ where
  obj _ := pt₃
  map _ := SingleObj.star _
  map₂ η := (show C₃ from η.1) * (show C₃ from η.2)
  map₂_id _ := rfl
  map₂_comp η θ := congrArg
    (fun x => (show C₃ from θ.1) * x * (show C₃ from η.2))
    (c3_mul_comm η.1 θ.2)
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

/-- The strong transformation with identity components and cells, into the delooping of `C₃`. -/
def trivTrans₃ {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ Deloop₃)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : C₃) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : C₃) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : C₃) = (G.mapComp f g).hom) :
    Pseudofunctor.StrongTrans F G where
  app _ := SingleObj.star _
  naturality _ := Iso.refl _
  naturality_naturality η := h₂ η
  naturality_id a := (hI a).symm
  naturality_comp f g := (hC f g).symm

/-- The adjoint equivalence built from `trivTrans₃`. -/
def trivEquiv₃ {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ Deloop₃)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : C₃) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : C₃) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : C₃) = (G.mapComp f g).hom) :
    Bicategory.Equivalence F G :=
  Equivalence.mkOfAdjointifyCounit (f := trivTrans₃ F G h₂ hI hC)
    (g := trivTrans₃ G F (fun η => (h₂ η).symm) (fun a => (hI a).symm) fun f g => (hC f g).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)

/-- Tensor and associator of the delooping of `C₃`. -/
def tensorAssoc₃ : TensorAssociator Deloop₃ :=
  ⟨T₃, trivEquiv₃ _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

/-- Unit and unitors of the delooping of `C₃`. -/
def tensorUnit₃ : TensorUnit tensorAssoc₃ :=
  ⟨pt₃, trivEquiv₃ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl),
    trivEquiv₃ _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

/-- The monoidal bicategory on the delooping of `C₃` with identity structure cells. -/
def deloopMB₃ : MonoidalBicategory Deloop₃ where
  toTensorAssociator := tensorAssoc₃
  pentagonator := ⟨fun _ _ _ _ => Iso.refl _, fun _ _ _ _ => rfl⟩
  associahedron _ _ _ _ _ := rfl
  tensorUnit := tensorUnit₃
  twoUnitors := ⟨fun _ _ => Iso.refl _, fun _ _ => rfl, fun _ _ => Iso.refl _, fun _ _ => rfl,
    fun _ _ => Iso.refl _, fun _ _ => rfl⟩
  unitPrism₂ _ _ _ := rfl
  unitPrism₃ _ _ _ := rfl

/-- The value in `C₃` of a 2-cell of `Deloop₃`. -/
def v₃ {a b : Deloop₃} {x y : a ⟶ b} (η : x ⟶ y) : C₃ := η

/-- The invertible 2-cell of `Deloop₃` with value `p`. -/
def isoOf₃ {a b : Deloop₃} {x y : a ⟶ b} (p : C₃) : x ≅ y :=
  ⟨p, (show C₃ from p⁻¹), inv_mul_cancel p, mul_inv_cancel p⟩

/-- The dual pair `(pt, pt, ⋆, ⋆, α, β)` of `deloopMB₃` with cusp values `α = a`, `β = b`. -/
def pairOf₃ (a b : C₃) : deloopMB₃.DualPair :=
  ⟨pt₃, pt₃, SingleObj.star _, SingleObj.star _, isoOf₃ a, isoOf₃ b⟩

/-- In the delooping of the cyclic group `C₃`, the Swallowtail composite (E) of
`(pt, pt, ⋆, ⋆, a, b)` is `α⁻¹ β = a⁻¹ * b`: catches a composite (E) read in the reverse
direction (`α ⊗ R` first, `L ⊗ β⁻¹` last, value `a * b⁻¹`), which the examples over `Perm Bool`
cannot see. Catalogue: qt-def-coherent-dual-pair. -/
theorem swallowtailEv₃ (a b : C₃) : v₃ (pairOf₃ a b).swallowtailEv.hom = a⁻¹ * b := by
  revert a b; decide +kernel

/-- In the delooping of the cyclic group `C₃`, the Swallowtail composite (C) of
`(pt, pt, ⋆, ⋆, a, b)` is `β⁻¹ α = b⁻¹ * a`: catches a composite (C) read in the reverse
direction (`β ⊗ L` first, `R ⊗ α⁻¹` last, value `b * a⁻¹`), which the examples over `Perm Bool`
cannot see. Catalogue: qt-def-coherent-dual-pair. -/
theorem swallowtailCoev₃ (a b : C₃) : v₃ (pairOf₃ a b).swallowtailCoev.hom = b⁻¹ * a := by
  revert a b; decide +kernel

/-- In the delooping of `C₃` a dual pair is coherent exactly when its two cusps have equal values.
Catalogue: qt-def-coherent-dual-pair. -/
theorem isCoherent_pairOf₃_iff (a b : C₃) : (pairOf₃ a b).IsCoherent ↔ a = b := by
  refine ⟨fun h => inv_mul_eq_one.mp
    ((swallowtailEv₃ a b).symm.trans (congrArg v₃ h.swallowtailEv_hom)), ?_⟩
  rintro rfl
  exact ⟨(swallowtailEv₃ a a).trans (inv_mul_cancel a),
    (swallowtailCoev₃ a a).trans (inv_mul_cancel a)⟩

section InvRows

variable {B : Type*} [Bicategory B] {M : MonoidalBicategory B}

/-- Characterisation: a dual pair is coherent iff the *inverses* of both Swallowtail composites
are identities, so the direction in which Figures 3, 4 are read cannot matter to coherence:
catches a coherence condition that holds for one reading direction and not the other.
Catalogue: qt-def-coherent-dual-pair. -/
theorem DualPair.isCoherent_iff_inv (P : M.DualPair) :
    P.IsCoherent ↔ P.swallowtailEv.inv = 𝟙 P.ev ∧ P.swallowtailCoev.inv = 𝟙 P.coev :=
  (isCoherent_iff P).trans
    (and_congr (hom_eq_id_iff_inv_eq_id _) (hom_eq_id_iff_inv_eq_id _))

end InvRows

section General

variable {B : Type*} [Bicategory B] (M : MonoidalBicategory B)

/-- In every monoidal bicategory the unit and the counit of the left unitor satisfy the triangle
identity, and so do those of the right unitor: each unitor with its chosen inverse is an adjoint
equivalence. -/
theorem unitorCells_triangle {X Y : B} (f : X ⟶ Y) :
    leftZigzagIso (M.unitorCells X Y f).1 (M.unitorCells X Y f).2.1 =
        λ_ (M.tensorUnit.lApp X) ≪≫ (ρ_ (M.tensorUnit.lApp X)).symm ∧
      leftZigzagIso (M.unitorCells X Y f).2.2.1 (M.unitorCells X Y f).2.2.2.1 =
        λ_ (M.tensorUnit.rApp X) ≪≫ (ρ_ (M.tensorUnit.rApp X)).symm :=
  ⟨(M.tensorUnit.leftUnitor.appEquivalence X).left_triangle,
    (M.tensorUnit.rightUnitor.appEquivalence X).left_triangle⟩

/-- The adjunction of an adjoint equivalence. -/
def adjunctionOf {a b : B} (e : a ≌ b) : e.hom ⊣ e.inv :=
  ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩

/-- The conjugate of a 2-cell between two adjoint equivalences, written with the unit of the one
and the counit of the other. -/
theorem conjugateEquiv_adjunctionOf {a b : B} (e e' : a ≌ b) (k : e.hom ≅ e'.hom) :
    (Iso.refl e.inv ≪⊗≫ whiskerLeftIso e.inv (e'.unit ≪≫ whiskerRightIso k.symm e'.inv) ≪⊗≫
      whiskerRightIso e.counit e'.inv ≪⊗≫ Iso.refl e'.inv).hom =
      conjugateEquiv (adjunctionOf e) (adjunctionOf e') k.inv := by
  rw [conjugateEquiv_apply']
  simp [adjunctionOf, bicategoricalIsoComp]

/-- In every monoidal bicategory the comparison `l•_I ≅ r•_I` is the conjugate of
`r_I ≅ l_I`, the inverse of `unitorComparison`, under the adjunctions of the two unitors with
their chosen inverses: Mathlib's bijection between the 2-cells of two left adjoints and those of
their right adjoints. -/
theorem unitorInvComparison_eq_conjugateEquiv :
    M.unitorInvComparison.hom =
      conjugateEquiv (adjunctionOf (M.tensorUnit.leftUnitor.appEquivalence M.tensorUnit.unit))
        (adjunctionOf (M.tensorUnit.rightUnitor.appEquivalence M.tensorUnit.unit))
        M.unitorComparison.inv :=
  conjugateEquiv_adjunctionOf (M.tensorUnit.leftUnitor.appEquivalence M.tensorUnit.unit)
    (M.tensorUnit.rightUnitor.appEquivalence M.tensorUnit.unit) M.unitorComparison

end General

section Cup

open DiscDeloop

/-- The first unit axiom of a monoidal bicategory for the pentagonator `π_{a,b,c,d} = abcd` and
identity 2-unitors on the bicategory with objects `ℤ/2` and 2-cells `ℤ/2`. -/
theorem unitPrism₂_cup :
    (twoUnitors (G := ZMod 2) (ZMod 2) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)).UnitPrism₂
      (pentagonator (ZMod 2) fun a b c d : ZMod 2 => a * b * c * d) := by
  intro a c d
  apply val_injective
  simp [bicategoricalComp]

/-- The second unit axiom of a monoidal bicategory for the pentagonator `π_{a,b,c,d} = abcd`
and identity 2-unitors on the bicategory with objects `ℤ/2` and 2-cells `ℤ/2`. -/
theorem unitPrism₃_cup :
    (twoUnitors (G := ZMod 2) (ZMod 2) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)).UnitPrism₃
      (pentagonator (ZMod 2) fun a b c d : ZMod 2 => a * b * c * d) := by
  intro a b d
  apply val_injective
  simp [bicategoricalComp]

/-- The monoidal bicategory with the elements of `ℤ/2` as objects, added by the tensor product,
one 1-cell from each object to itself, the elements of `ℤ/2` as 2-cells, identity 2-unitors and
the pentagonator `π_{a,b,c,d} = abcd`: its associativity constraint is not trivial. -/
def monoidalCup : MonoidalBicategory (DiscDeloop (ZMod 2) (ZMod 2)) where
  toTensorAssociator := tensorAssociator (ZMod 2) (ZMod 2)
  pentagonator := pentagonator (ZMod 2) fun a b c d => a * b * c * d
  associahedron := (associahedron_iff _).mpr (by decide)
  tensorUnit := tensorUnit (ZMod 2) (ZMod 2)
  twoUnitors := twoUnitors (ZMod 2) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
  unitPrism₂ := unitPrism₂_cup
  unitPrism₃ := unitPrism₃_cup

/-- The dual pair of `monoidalCup` on the object `1` with itself, with the only possible
evaluation and coevaluation (`1 + 1 = 0` is the unit) and the cusp isomorphisms `α = a`,
`β = b`. -/
def cupPair (a b : ZMod 2) : monoidalCup.DualPair where
  left := ⟨1⟩
  right := ⟨1⟩
  ev := ⟨show (⟨(1 : ZMod 2) + 1⟩ : DiscDeloop (ZMod 2) (ZMod 2)) = ⟨0⟩ from
    congrArg DiscDeloop.mk (by decide)⟩
  coev := ⟨show (⟨0⟩ : DiscDeloop (ZMod 2) (ZMod 2)) = ⟨(1 : ZMod 2) + 1⟩ from
    congrArg DiscDeloop.mk (by decide)⟩
  cuspLeft := DiscDeloop.isoOf a
  cuspRight := DiscDeloop.isoOf b

/-- In `monoidalCup` the Swallowtail composite (E) of the dual pair with cusp isomorphisms `a`,
`b` is `a + b + 1`: besides the two cusp isomorphisms it contains the pentagonator
`π_{L,R,L,R}`, whose value at the object `1` is `1`. -/
theorem swallowtailEv_cupPair (a b : ZMod 2) :
    val (ZMod 2) (cupPair a b).swallowtailEv.hom = a + b + 1 := by
  revert a b; decide +kernel

/-- In `monoidalCup` the Swallowtail composite (C) of the dual pair with cusp isomorphisms `a`,
`b` is `a + b + 1`: besides the two cusp isomorphisms it contains the pentagonator
`π_{R,L,R,L}`, whose value at the object `1` is `1`. -/
theorem swallowtailCoev_cupPair (a b : ZMod 2) :
    val (ZMod 2) (cupPair a b).swallowtailCoev.hom = a + b + 1 := by
  revert a b; decide +kernel

/-- In `monoidalCup` the constraint part of the Swallowtail composite (E), between the left
cusp composite tensored with `R` and `L` tensored with the right cusp composite, is the 2-cell
`1`: of its constraint cells only the pentagonator `π_{L,R,L,R}` at the object `1` is not an
identity. -/
theorem swallowtailEvCore_cup (a b : ZMod 2) :
    val (ZMod 2) (monoidalCup.swallowtailEvCore (cupPair a b).ev (cupPair a b).coev).hom = 1 := by
  revert a b; decide +kernel

/-- In `monoidalCup` the constraint part of the Swallowtail composite (C) is the 2-cell `1`,
the pentagonator `π_{R,L,R,L}` at the object `1`. -/
theorem swallowtailCoevCore_cup (a b : ZMod 2) :
    val (ZMod 2) (monoidalCup.swallowtailCoevCore (cupPair a b).ev (cupPair a b).coev).hom = 1 := by
  revert a b; decide +kernel

/-- In `monoidalCup` the dual pair with cusp isomorphisms `a`, `b` is coherent exactly when
`a + b = 1`: the cusp isomorphisms have to differ by the pentagonator. -/
theorem isCoherent_cupPair_iff (a b : ZMod 2) : (cupPair a b).IsCoherent ↔ a + b = 1 := by
  have hE := swallowtailEv_cupPair a b
  have hC := swallowtailCoev_cupPair a b
  constructor
  · intro h
    have h0 : (0 : ZMod 2) = a + b + 1 :=
      (congrArg (val (ZMod 2)) h.swallowtailEv_hom).symm.trans hE
    exact (show ∀ x : ZMod 2, 0 = x + 1 → x = 1 by decide) _ h0
  · intro h
    have h0 : a + b + 1 = 0 := by rw [h]; decide
    exact ⟨val_injective (hE.trans h0), val_injective (hC.trans h0)⟩

/-- In `monoidalCup` the dual pair whose two cusp isomorphisms are identity 2-cells is not
coherent. -/
theorem not_isCoherent_cupPair_zero : ¬ (cupPair 0 0).IsCoherent := fun h =>
  absurd ((isCoherent_cupPair_iff 0 0).1 h) (by decide)

/-- The monoidal bicategory with the elements of `ℤ/2` as objects, one 1-cell from each object
to itself, the elements of `ℤ/3` as 2-cells and identity constraint 2-cells. -/
def monoidalThree : MonoidalBicategory (DiscDeloop (ZMod 2) (ZMod 3)) where
  toTensorAssociator := tensorAssociator (ZMod 2) (ZMod 3)
  pentagonator := pentagonator (ZMod 3) fun _ _ _ _ => 0
  associahedron := (associahedron_iff _).mpr (by decide)
  tensorUnit := tensorUnit (ZMod 2) (ZMod 3)
  twoUnitors := twoUnitors (ZMod 3) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
  unitPrism₂ := by
    intro a c d
    apply val_injective
    simp [bicategoricalComp]
  unitPrism₃ := by
    intro a b d
    apply val_injective
    simp [bicategoricalComp]

/-- The dual pair of `monoidalThree` on the object `1` with itself, with the cusp isomorphisms
`α = a`, `β = b` in `ℤ/3`. -/
def threePair (a b : ZMod 3) : monoidalThree.DualPair where
  left := ⟨1⟩
  right := ⟨1⟩
  ev := ⟨show (⟨(1 : ZMod 2) + 1⟩ : DiscDeloop (ZMod 2) (ZMod 3)) = ⟨0⟩ from
    congrArg DiscDeloop.mk (by decide)⟩
  coev := ⟨show (⟨0⟩ : DiscDeloop (ZMod 2) (ZMod 3)) = ⟨(1 : ZMod 2) + 1⟩ from
    congrArg DiscDeloop.mk (by decide)⟩
  cuspLeft := DiscDeloop.isoOf a
  cuspRight := DiscDeloop.isoOf b

/-- With identity constraint 2-cells and 2-cells in `ℤ/3`, the Swallowtail composite (E) of the
dual pair with cusp isomorphisms `a`, `b` is `b - a`: the inverse of `α` and then `β`, not the
other way round. -/
theorem swallowtailEv_threePair (a b : ZMod 3) :
    val (ZMod 3) (threePair a b).swallowtailEv.hom = b - a := by
  revert a b; decide +kernel

/-- With identity constraint 2-cells and 2-cells in `ℤ/3`, the Swallowtail composite (C) of the
dual pair with cusp isomorphisms `a`, `b` is `a - b`: the inverse of `β` and then `α`. -/
theorem swallowtailCoev_threePair (a b : ZMod 3) :
    val (ZMod 3) (threePair a b).swallowtailCoev.hom = a - b := by
  revert a b; decide +kernel

/-- With identity constraint 2-cells the constraint parts of both Swallowtail composites are
identity 2-cells, so the composites consist of the cusp isomorphisms alone. -/
theorem swallowtailCore_three (a b : ZMod 3) :
    val (ZMod 3)
        (monoidalThree.swallowtailEvCore (threePair a b).ev (threePair a b).coev).hom = 0 ∧
      val (ZMod 3)
        (monoidalThree.swallowtailCoevCore (threePair a b).ev (threePair a b).coev).hom = 0 := by
  revert a b; decide +kernel

end Cup

section ExactPairing

open MonoidalCategory

universe v₁ u₁

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]

/-- The dual pair of a duality of a monoidal category `C`, in the monoidal bicategory with the
objects and morphisms of `C` and only identity 2-cells: for an exact pairing of `X` with `Y`,
with evaluation `Y ⊗ X ⟶ 𝟙` and coevaluation `𝟙 ⟶ X ⊗ Y`, the pair `⟨Y, X⟩`. The cusp
composites are identities by the triangle identities, and the cusp isomorphisms are identity
2-cells. -/
def ofExactPairing (X Y : C) [ExactPairing X Y] :
    (LocallyDiscrete.monoidalBicategory C).DualPair where
  left := ⟨Y⟩
  right := ⟨X⟩
  ev := ⟨ε_ X Y⟩
  coev := ⟨η_ X Y⟩
  cuspLeft := LocallyDiscrete.isoOfEq (by
    change (ρ_ Y).inv ≫ (𝟙 Y ⊗ₘ η_ X Y) ≫ (α_ Y X Y).inv ≫ (ε_ X Y ⊗ₘ 𝟙 Y) ≫ (λ_ Y).hom = 𝟙 Y
    rw [id_tensorHom, tensorHom_id, ExactPairing.coevaluation_evaluation_assoc]
    simp)
  cuspRight := LocallyDiscrete.isoOfEq (by
    change (λ_ X).inv ≫ (η_ X Y ⊗ₘ 𝟙 X) ≫ (α_ X Y X).hom ≫ (𝟙 X ⊗ₘ ε_ X Y) ≫ (ρ_ X).hom = 𝟙 X
    rw [id_tensorHom, tensorHom_id, ExactPairing.evaluation_coevaluation_assoc]
    simp)

/-- Both Swallowtail composites of the dual pair of a duality of a monoidal category are
identity 2-cells: the bicategory has no other 2-cells. -/
theorem ofExactPairing_swallowtail (X Y : C) [ExactPairing X Y] :
    (ofExactPairing C X Y).swallowtailEv.hom = 𝟙 (ofExactPairing C X Y).ev ∧
      (ofExactPairing C X Y).swallowtailCoev.hom = 𝟙 (ofExactPairing C X Y).coev :=
  ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The dual pair of a duality of a monoidal category is coherent. -/
theorem ofExactPairing_isCoherent (X Y : C) [ExactPairing X Y] :
    (ofExactPairing C X Y).IsCoherent :=
  ⟨(ofExactPairing_swallowtail C X Y).1, (ofExactPairing_swallowtail C X Y).2⟩

/-- The example `⟨(ℚ²)*, ℚ²⟩` in finite-dimensional rational vector spaces, with the
contraction `(ℚ²)* ⊗ ℚ² ⟶ ℚ` as evaluation and the canonical element `ℚ ⟶ ℚ² ⊗ (ℚ²)*` as
coevaluation, is a coherent dual pair. -/
theorem exists_isCoherent_plane :
    ∃ P : (LocallyDiscrete.monoidalBicategory (FGModuleCat ℚ)).DualPair,
      P.left = ⟨FGModuleCat.FGModuleCatDual ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ))⟩ ∧
        P.right = ⟨FGModuleCat.of ℚ (Fin 2 → ℚ)⟩ ∧
        HEq P.ev.as (FGModuleCat.FGModuleCatEvaluation ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ))) ∧
        HEq P.coev.as (FGModuleCat.FGModuleCatCoevaluation ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ))) ∧
        P.IsCoherent :=
  ⟨ofExactPairing (FGModuleCat ℚ) (FGModuleCat.of ℚ (Fin 2 → ℚ))
      (FGModuleCat.FGModuleCatDual ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ))),
    rfl, rfl, HEq.rfl, HEq.rfl, ofExactPairing_isCoherent _ _ _⟩

end ExactPairing

section Universal

/-- The `i`-th basis vector of `ℤ⁸`. -/
def basisVec (i : Fin 8) : Fin 8 → ℤ := fun j => if j = i then 1 else 0

/-- The monoidal structure on the double delooping of `ℤ⁸` (one object, one 1-cell, the vectors
of `ℤ⁸` as 2-cells) whose structure 2-cells are basis vectors: the inverse tensorator `c` and
the inverse naturality cells `c` of the unitors (coordinate `0`), the unit `e` of the associator
(coordinate `1`), the units `eₗ`, `eᵣ` of the two unitors (coordinates `2`, `3`), the 2-unitor
`μ⁻¹ = m` (coordinate `4`) and the pentagonator `p` (coordinate `5`); the other two 2-unitors are
then `λ⁻¹ = p + 3c` and `ρ⁻¹ = p + c`. As `ℤ⁸` is free on its basis, a value computed here is the
general formula in these parameters. -/
def monoidalUniversal : MonoidalBicategory (DoubleDeloop (Fin 8 → ℤ)) :=
  DoubleDeloop.monoidalBicategory (basisVec 0) (basisVec 1) (basisVec 2) (basisVec 3) (basisVec 4)
    (basisVec 5)

/-- The dual pair of `monoidalUniversal` whose cusp isomorphisms `α`, `β` are the last two basis
vectors (coordinates `6`, `7`). -/
def universalPair : monoidalUniversal.DualPair where
  left := DoubleDeloop.pt _
  right := DoubleDeloop.pt _
  ev := 𝟙 _
  coev := 𝟙 _
  cuspLeft := DoubleDeloop.isoOf (basisVec 6)
  cuspRight := DoubleDeloop.isoOf (basisVec 7)

/-- In the double delooping of `ℤ⁸` the Swallowtail composite (E) is
`-8c - e + eₗ - eᵣ + 2m - 4p - α + β`: every kind of constraint cell enters it, the inverse of
`α` and `β` itself once each. -/
theorem swallowtailEv_universalPair :
    DoubleDeloop.val (Fin 8 → ℤ) universalPair.swallowtailEv.hom =
      ![-8, -1, 1, -1, 2, -4, -1, 1] := by
  decide +kernel

/-- In the double delooping of `ℤ⁸` the Swallowtail composite (C) is
`8c + e - eₗ + eᵣ - 2m + 4p + α - β`. -/
theorem swallowtailCoev_universalPair :
    DoubleDeloop.val (Fin 8 → ℤ) universalPair.swallowtailCoev.hom =
      ![8, 1, -1, 1, -2, 4, 1, -1] := by
  decide +kernel

/-- The two Swallowtail composites of the universal dual pair are opposite 2-cells, so that one
is an identity exactly when the other is, whatever the constraint cells: this is what the
source's Theorem 2.7 (a dual pair satisfying either Swallowtail equation satisfies both) asks
of the two pastings, which are defined separately. -/
theorem swallowtailEv_add_swallowtailCoev_universalPair :
    DoubleDeloop.val (Fin 8 → ℤ) universalPair.swallowtailEv.hom +
      DoubleDeloop.val (Fin 8 → ℤ) universalPair.swallowtailCoev.hom = 0 := by
  decide +kernel

/-- The constraint parts of the two Swallowtail composites in the double delooping of `ℤ⁸`:
`-8c - e + eₗ - eᵣ + 2m - 4p` and its opposite; the cusp isomorphisms do not enter. -/
theorem swallowtailCore_universal :
    DoubleDeloop.val (Fin 8 → ℤ)
        (monoidalUniversal.swallowtailEvCore universalPair.ev universalPair.coev).hom =
        ![-8, -1, 1, -1, 2, -4, 0, 0] ∧
      DoubleDeloop.val (Fin 8 → ℤ)
        (monoidalUniversal.swallowtailCoevCore universalPair.ev universalPair.coev).hom =
        ![8, 1, -1, 1, -2, 4, 0, 0] := by
  decide +kernel

/-- Distributing `- ⊗ 1_W` and `1_W ⊗ -` over a composite of five 1-cells takes four inverse
tensorators: in the double delooping of `ℤ⁸` both 2-cells are `4c`. -/
theorem pathTensor_universal :
    DoubleDeloop.val (Fin 8 → ℤ)
        (monoidalUniversal.pathTensorId (𝟙 universalPair.left) (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _)
          universalPair.right).hom = ![4, 0, 0, 0, 0, 0, 0, 0] ∧
      DoubleDeloop.val (Fin 8 → ℤ)
        (monoidalUniversal.idTensorPath universalPair.right (𝟙 universalPair.left) (𝟙 _) (𝟙 _)
          (𝟙 _) (𝟙 _)).hom = ![4, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- Distributing `1_W ⊗ -` over a composite of five 1-cells: in the double delooping of `ℤ⁸` the
2-cell of `idTensorPath`, from `1_W ⊗ (f₁ ≫ ⋯ ≫ f₅)` to the composite of the `1_W ⊗ fᵢ`, is
`4c`, four inverse tensorators, and not `-4c`. -/
theorem idTensorPath_universal :
    DoubleDeloop.val (Fin 8 → ℤ)
        (monoidalUniversal.idTensorPath universalPair.right (𝟙 universalPair.left) (𝟙 _) (𝟙 _)
          (𝟙 _) (𝟙 _)).hom = ![4, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- The six cells of `unitorCells` in the double delooping of `ℤ⁸`: the unit `eₗ` and the
counit `-eₗ` of the left unitor, the unit `eᵣ` and the counit `-eᵣ` of the right unitor, and
the naturality cells `c`, `c` of the two inverse unitors. -/
theorem unitorCells_universal :
    DoubleDeloop.val (Fin 8 → ℤ)
        (monoidalUniversal.unitorCells _ _ (𝟙 universalPair.left)).1.hom =
        basisVec 2 ∧
      DoubleDeloop.val (Fin 8 → ℤ)
        (monoidalUniversal.unitorCells _ _ (𝟙 universalPair.left)).2.1.hom =
        -basisVec 2 ∧
      DoubleDeloop.val (Fin 8 → ℤ)
        (monoidalUniversal.unitorCells _ _ (𝟙 universalPair.left)).2.2.1.hom =
        basisVec 3 ∧
      DoubleDeloop.val (Fin 8 → ℤ)
        (monoidalUniversal.unitorCells _ _ (𝟙 universalPair.left)).2.2.2.1.hom =
        -basisVec 3 ∧
      DoubleDeloop.val (Fin 8 → ℤ)
        (monoidalUniversal.unitorCells _ _ (𝟙 universalPair.left)).2.2.2.2.1.hom =
        basisVec 0 ∧
      DoubleDeloop.val (Fin 8 → ℤ)
        (monoidalUniversal.unitorCells _ _ (𝟙 universalPair.left)).2.2.2.2.2.hom =
        basisVec 0 := by
  decide +kernel

/-- The comparisons `l_I ≅ r_I` and `l•_I ≅ r•_I` in the double delooping of `ℤ⁸` are
`-2c + m - p` and `2c - eₗ + eᵣ - m + p`: the second is the opposite of the first, corrected by
the units of the two unitors. -/
theorem unitorComparison_universal :
    DoubleDeloop.val (Fin 8 → ℤ) monoidalUniversal.unitorComparison.hom =
        ![-2, 0, 0, 0, 1, -1, 0, 0] ∧
      DoubleDeloop.val (Fin 8 → ℤ) monoidalUniversal.unitorInvComparison.hom =
        ![2, 0, -1, 1, -1, 1, 0, 0] := by
  decide +kernel

/-- The unit as a dual of itself: `e = l_I`, `c = l•_I`, with cusp isomorphisms pasted from the
cells of `M` alone. -/
def unitPair {B : Type*} [Bicategory B] (M : MonoidalBicategory B) : M.DualPair where
  left := M.tensorUnit.unit
  right := M.tensorUnit.unit
  ev := M.tensorUnit.lApp M.tensorUnit.unit
  coev := M.tensorUnit.leftUnitor.inv.app M.tensorUnit.unit
  cuspLeft :=
    let I := M.tensorUnit.unit
    let l : M.tensorObj I I ⟶ I := M.tensorUnit.lApp I
    let r : M.tensorObj I I ⟶ I := M.tensorUnit.rApp I
    let li : I ⟶ M.tensorObj I I := M.tensorUnit.leftUnitor.inv.app I
    let ri : I ⟶ M.tensorObj I I := M.tensorUnit.rightUnitor.inv.app I
    let εl : li ≫ l ≅ 𝟙 I := (M.tensorUnit.leftUnitor.appEquivalence I).counit
    let εr : ri ≫ r ≅ 𝟙 I := (M.tensorUnit.rightUnitor.appEquivalence I).counit
    let n : M.tensorHom (𝟙 I) li ≫ M.tensorUnit.lApp (M.tensorObj I I) ≅ l ≫ li :=
      M.tensorUnit.lNat li
    let k : l ≅ r := M.unitorComparison
    let t₂ := M.tensorHom (𝟙 I) li
    Iso.refl (ri ≫ t₂ ≫ M.assocInvApp I I I ≫ M.tensorHom l (𝟙 I) ≫ l) ≪⊗≫
      whiskerLeftIso (ri ≫ t₂ ≫ M.assocInvApp I I I)
        (whiskerRightIso (M.twoUnitors.leftApp I I).symm l) ≪⊗≫
      whiskerLeftIso (ri ≫ t₂)
        (whiskerRightIso (M.assocCounitIso I I I) (M.tensorUnit.lApp (M.tensorObj I I) ≫ l)) ≪⊗≫
      whiskerLeftIso ri (whiskerRightIso n l) ≪⊗≫
      whiskerLeftIso (ri ≫ l) εl ≪⊗≫
      whiskerLeftIso ri k ≪⊗≫
      εr ≪⊗≫ Iso.refl (𝟙 I)
  cuspRight :=
    let I := M.tensorUnit.unit
    let l : M.tensorObj I I ⟶ I := M.tensorUnit.lApp I
    let r : M.tensorObj I I ⟶ I := M.tensorUnit.rApp I
    let li : I ⟶ M.tensorObj I I := M.tensorUnit.leftUnitor.inv.app I
    let εl : li ≫ l ≅ 𝟙 I := (M.tensorUnit.leftUnitor.appEquivalence I).counit
    let k : l ≅ r := M.unitorComparison
    let t₁ := M.tensorHom li (𝟙 I)
    Iso.refl (li ≫ t₁ ≫ M.assocApp I I I ≫ M.tensorHom (𝟙 I) l ≫ r) ≪⊗≫
      whiskerLeftIso (li ≫ t₁) (whiskerRightIso (M.twoUnitors.middleApp I I) r) ≪⊗≫
      whiskerLeftIso (li ≫ t₁)
        (whiskerRightIso (M.tensorHomIso k.symm (Iso.refl (𝟙 I))) r) ≪⊗≫
      whiskerLeftIso li (whiskerRightIso (M.whiskerTensorRight εl.symm I).symm r) ≪⊗≫
      whiskerLeftIso li k.symm ≪⊗≫
      εl ≪⊗≫ Iso.refl (𝟙 I)

/-- The unit pair of `monoidalUniversal` has cusp isomorphisms that are not identities: they
involve the tensorator, the unitors, the 2-unitors and the pentagonator. -/
theorem unitPair_cusps_universal :
    DoubleDeloop.val (Fin 8 → ℤ) (unitPair monoidalUniversal).cuspLeft.hom =
        ![-6, -1, -1, -1, 1, -2, 0, 0] ∧
      DoubleDeloop.val (Fin 8 → ℤ) (unitPair monoidalUniversal).cuspRight.hom =
        ![2, 0, -2, 0, -1, 2, 0, 0] := by
  decide +kernel

/-- The known value: the unit object with its unitors is a coherent dual of itself.  The cusp
isomorphisms are pasted from the 2-unitors, the unitor cells and the associator alone, so that
both Swallowtail composites vanish only if their constraint parts contain each of these cells
with its proper multiplicity and sign, whatever values these cells have. -/
theorem isCoherent_unitPair_universal : (unitPair monoidalUniversal).IsCoherent :=
  ⟨DoubleDeloop.val_injective (by decide +kernel), DoubleDeloop.val_injective (by decide +kernel)⟩

/-- The two adjoint equivalences of the unitors satisfy the triangle identity in
`monoidalUniversal`: the unit whiskered by the unitor, then the counit, is the identity. -/
theorem unitorCells_triangle_universal :
    let u := monoidalUniversal.unitorCells _ _ (𝟙 universalPair.left)
    DoubleDeloop.val (Fin 8 → ℤ) u.1.hom + DoubleDeloop.val (Fin 8 → ℤ) u.2.1.hom = 0 ∧
      DoubleDeloop.val (Fin 8 → ℤ) u.2.2.1.hom + DoubleDeloop.val (Fin 8 → ℤ) u.2.2.2.1.hom = 0 := by
  decide +kernel

/-- Distributing over five identities and then removing each tensor of identities is removing
the one tensor of identities, as the unit law of a pseudofunctor asks. -/
theorem pathTensor_identities_universal :
    let W := universalPair.right
    let o := DoubleDeloop.val (Fin 8 → ℤ) (monoidalUniversal.tensorIdIso W W).hom
    DoubleDeloop.val (Fin 8 → ℤ) (monoidalUniversal.pathTensorId (𝟙 W) (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _)
        W).hom + (5 : ℤ) • o = o ∧
      DoubleDeloop.val (Fin 8 → ℤ) (monoidalUniversal.idTensorPath W (𝟙 W) (𝟙 _) (𝟙 _) (𝟙 _)
        (𝟙 _)).hom + (5 : ℤ) • o = o := by
  decide +kernel

end Universal

/-- Coherence is a condition on the cusp isomorphisms and not part of the notion of a dual pair:
there is a dual pair that is not coherent. In the delooping of `ℤ/2` the pair with `α = 1`,
`β = swap` is one. -/
theorem exists_dualPair_not_isCoherent :
    ∃ (B : Type) (_ : Bicategory.{0, 0} B) (M : MonoidalBicategory B) (P : M.DualPair),
      ¬ P.IsCoherent :=
  ⟨_, _, deloopMB, pairOf 1 sw, not_isCoherent_pairOf_one_sw⟩

end CategoryTheory.Bicategory.DualPairSanity

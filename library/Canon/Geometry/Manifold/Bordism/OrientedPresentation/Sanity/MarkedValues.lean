/-
Values of sentences and paragraphs in algebras and bimodules, followed on marked elements.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.CategoryTheory.Bicategory.Monoidal.Paragraph
import Canon.Lemmas.Morita.FrobeniusDual
import Canon.Lemmas.Morita.SymmetricNames

/-!
# Marked elements of the values of sentences

Let the generating objects and 1-morphisms of a symmetric monoidal computad have values in the
bicategory of algebras, bimodules and their maps, with a marked element in each of the bimodules.
Then the bimodule of every sentence has a marked element, and the structure 2-cells carry marked
elements to marked elements.  Where the marked element generates the bimodule, a map out of it is
determined by its value there; so an equation between two paragraphs becomes an equation between
two elements, in which the coherence paragraphs do not appear.

## Main definitions

* `Morita.Alg2.MarkedValues`: values of the generating objects and 1-morphisms, with marked
  elements.
* `Morita.Alg2.MarkedValues.Keeps`, `Morita.Alg2.MarkedValues.Carries`: the value of a paragraph
  at the marked element is the marked element, or a sum of multiples of it.

## Main results

* `Morita.Alg2.MarkedValues.keeps_of_isCoherence`: coherence paragraphs keep marked elements.
* `Morita.Alg2.MarkedValues.cell_eq_of_flip_cup`, `Morita.Alg2.MarkedValues.cell_eq_of_flip_cap`:
  the two sides of a cusp flip have the same value.
* `Morita.Alg2.zigzagIso`: the zig-zag of the multiplication of a commutative algebra, as a
  bimodule into and out of the base ring, is the identity.
-/

universe u v

open CategoryTheory CategoryTheory.Bicategory MulOpposite
open scoped TensorProduct

noncomputable section

namespace CategoryTheory.Bicategory

variable {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a} {η : 𝟙 a ⟶ f ≫ g}
  {ε : g ≫ f ⟶ 𝟙 b}

/-- The first triangle identity as a pasting between the unitors and across the associator. -/
theorem pasting_eq_of_leftZigzag (h : leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv) :
    ((((λ_ f).inv ≫ η ▷ f ≫ (f ≫ g) ◁ 𝟙 f) ≫ (α_ f g f).hom) ≫
      𝟙 f ▷ (g ≫ f) ≫ f ◁ ε) ≫ (ρ_ f).hom = 𝟙 f := by
  trans (λ_ f).inv ≫ leftZigzag η ε ≫ (ρ_ f).hom
  · simp [leftZigzag, bicategoricalComp]
  · simp [h]

/-- The second triangle identity as a pasting between the unitors and across the associator. -/
theorem pasting_eq_of_rightZigzag (h : rightZigzag η ε = (ρ_ g).hom ≫ (λ_ g).inv) :
    ((((ρ_ g).inv ≫ 𝟙 g ▷ 𝟙 a ≫ g ◁ η) ≫ (α_ g f g).inv) ≫
      ε ▷ g ≫ 𝟙 b ◁ 𝟙 g) ≫ (λ_ g).hom = 𝟙 g := by
  trans (ρ_ g).inv ≫ rightZigzag η ε ≫ (λ_ g).hom
  · simp [rightZigzag, bicategoricalComp]
  · simp [h]

end CategoryTheory.Bicategory

namespace Morita.Alg2

section Multiplication

open SplitAlgebraDual

variable (k : Type u) [CommRing k] (S : Type u) [CommRing S] [Algebra k S]

/-- The exchange of the two factors of `S ⊗ S`. -/
abbrev swap : of k (S ⊗[k] S) ⟶ of k (S ⊗[k] S) :=
  (braiding k).bApp (of k S) (of k S)

/-- The multiplication is commutative: an isomorphism from the exchange of the factors followed
by the evaluation to the evaluation. -/
def evSwapIso : swap k S ≫ multEv k S ≅ multEv k S :=
  (squareIso (M := multEv k S) (N := multEv k S)
    (eA := Algebra.TensorProduct.comm k S S) (eB := AlgEquiv.refl) (φ := LinearEquiv.refl k S)
    ⟨fun a (x : S) => by
      show Algebra.TensorProduct.lmul' k a * x =
        Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.comm k S S a) * x
      congr 1
      induction a using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [mul_comm]
      | add x y hx hy => simp only [map_add, hx, hy],
    fun _ _ => rfl⟩).symm ≪≫
    whiskerLeftIso (multEv k S) (idIsoCompanionRefl (of k k)).symm ≪≫ ρ_ _

/-- The multiplication is commutative: an isomorphism from the coevaluation followed by the
exchange of the factors to the coevaluation. -/
def coevSwapIso : multCoev k S ≫ swap k S ≅ multCoev k S :=
  squareIso (M := multCoev k S) (N := multCoev k S)
    (eB := Algebra.TensorProduct.comm k S S) (eA := AlgEquiv.refl) (φ := LinearEquiv.refl k S)
    ⟨fun _ _ => rfl, fun b (x : S) => by
      show x * Algebra.TensorProduct.lmul' k b.unop =
        x * Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.comm k S S b.unop)
      congr 1
      induction b.unop using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [mul_comm]
      | add x y hx hy => simp only [map_add, hx, hy]⟩ ≪≫
    whiskerRightIso (idIsoCompanionRefl (of k k)).symm (multCoev k S) ≪≫ λ_ _

theorem evSwapIso_one : (evSwapIso k S).hom
    (Bimodule.tmul (swap k S).str (multEv k S).str (1 : S ⊗[k] S) (1 : S)) = (1 : S) := by
  show Algebra.TensorProduct.lmul' k (1 : S ⊗[k] S) * (1 : S) * algebraMap k S 1 = 1
  simp

theorem coevSwapIso_one : (coevSwapIso k S).hom
    (Bimodule.tmul (multCoev k S).str (swap k S).str (1 : S) (1 : S ⊗[k] S)) = (1 : S) := by
  show algebraMap k S 1 * ((1 : S) *
    Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.comm k S S (1 : S ⊗[k] S))) = 1
  simp

/-- The first factor of the zig-zag of the evaluation and the coevaluation: the unitor to
`S ⊗ k`. -/
abbrev cuspFactor₁ : of k S ⟶ of k (S ⊗[k] k) :=
  companion (A := of k S) (B := of k (S ⊗[k] k)) (Algebra.TensorProduct.rid k k S).symm

/-- The second factor of the zig-zag: the coevaluation on the right of `S`. -/
abbrev cuspFactor₂ : of k (S ⊗[k] k) ⟶ of k (S ⊗[k] (S ⊗[k] S)) :=
  tensorHom (𝟙 (of k S)) (multCoev k S)

/-- The third factor of the zig-zag: the associator. -/
abbrev cuspFactor₃ : of k (S ⊗[k] (S ⊗[k] S)) ⟶ of k ((S ⊗[k] S) ⊗[k] S) :=
  companion (A := of k (S ⊗[k] (S ⊗[k] S))) (B := of k ((S ⊗[k] S) ⊗[k] S))
    (Algebra.TensorProduct.assoc k k k S S S).symm

/-- The fourth factor of the zig-zag: the evaluation on the left of `S`. -/
abbrev cuspFactor₄ : of k ((S ⊗[k] S) ⊗[k] S) ⟶ of k (k ⊗[k] S) :=
  tensorHom (multEv k S) (𝟙 (of k S))

/-- The fifth factor of the zig-zag: the unitor from `k ⊗ S`. -/
abbrev cuspFactor₅ : of k (k ⊗[k] S) ⟶ of k S :=
  companion (A := of k (k ⊗[k] S)) (B := of k S) (Algebra.TensorProduct.lid k S)

/-- The zig-zag of the evaluation and the coevaluation is the identity. -/
def zigzagIso : (((cuspFactor₁ k S ≫ cuspFactor₂ k S) ≫ cuspFactor₃ k S) ≫ cuspFactor₄ k S) ≫
    cuspFactor₅ k S ≅ 𝟙 (of k S) :=
  (α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ α_ _ _ _ :
    (((cuspFactor₁ k S ≫ cuspFactor₂ k S) ≫ cuspFactor₃ k S) ≫ cuspFactor₄ k S) ≫
      cuspFactor₅ k S ≅ leftCusp k S) ≪≫ leftCuspIso k S

theorem zigzagIso_one : (zigzagIso k S).hom (Bimodule.tmul _ (cuspFactor₅ k S).str
    (Bimodule.tmul _ (cuspFactor₄ k S).str (Bimodule.tmul _ (cuspFactor₃ k S).str
      (Bimodule.tmul (cuspFactor₁ k S).str (cuspFactor₂ k S).str (1 : S) ((1 : S) ⊗ₜ[k] (1 : S)))
      (1 : S ⊗[k] (S ⊗[k] S))) ((1 : S) ⊗ₜ[k] (1 : S))) (1 : k ⊗[k] S)) = (1 : S) :=
  (map_leftCuspElt k S 1 1).trans (mul_one 1)

end Multiplication

/-- The algebra of a word in generating objects with given algebras. -/
abbrev wordOf {k : Type u} [CommRing k] {G₀ : Type v} (o : G₀ → Alg2.{u} k)
    (a : FreeMonoidalCategory G₀) : Alg2.{u} k :=
  (symMonBicat k).evalWord o a

/-- Values of the generating objects and 1-morphisms of a symmetric monoidal computad in algebras
and bimodules, with an element of each of the bimodules. -/
structure MarkedValues (k : Type u) [CommRing k] {G₀ : Type v}
    (G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type v) where
  /-- The algebra of a generating object. -/
  obj : G₀ → Alg2.{u} k
  /-- The bimodule of a generating 1-morphism. -/
  hom : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (wordOf obj a ⟶ wordOf obj b)
  /-- The marked element of the bimodule of a generating 1-morphism. -/
  unit : ∀ {a b : FreeMonoidalCategory G₀} (f : G₁ a b), (hom f).carrier

namespace MarkedValues

variable {k : Type u} [CommRing k] {G₀ : Type v}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type v} (V : MarkedValues k G₁)
  {a b c d : FreeMonoidalCategory G₀}

/-- The algebra of a word. -/
abbrev word (a : FreeMonoidalCategory G₀) : Alg2.{u} k :=
  wordOf V.obj a

/-- The bimodule of a sentence. -/
abbrev val (f : BinarySentence G₁ a b) : V.word a ⟶ V.word b :=
  (symMonBicat k).evalSentence V.obj V.hom f

/-- The unit is marked in the value of a symbol. -/
@[reducible]
def symHom : {a b : FreeMonoidalCategory G₀} → (x : BinaryWord₁.Symbol G₀ a b) →
    Based (A := V.word a) (B := V.word b) ((symMonBicat k).evalSymbolHom V.obj x)
  | _, _, .id _ => Based.id _
  | _, _, .assoc _ _ _ => Based.assocApp _ _ _
  | _, _, .leftUnitor _ => Based.lApp _
  | _, _, .rightUnitor _ => Based.companion _
  | _, _, .braid _ _ => Based.bApp _ _

/-- The unit is marked in the value of the inverse of a symbol. -/
@[reducible]
def symInv : {a b : FreeMonoidalCategory G₀} → (x : BinaryWord₁.Symbol G₀ a b) →
    Based (A := V.word b) (B := V.word a)
      ((symMonBicat k).evalSymbolInv V.obj (fun _ => 𝟙 _) x)
  | _, _, .id _ => Based.id _
  | _, _, .assoc _ _ _ => Based.assocInvApp _ _ _
  | _, _, .leftUnitor _ => Based.companion _
  | _, _, .rightUnitor _ => Based.rApp _
  | _, _, .braid _ _ => Based.bInvApp _ _

/-- The marked element of the bimodule of a sentence: the tensor product of the marked elements
of its words. -/
@[reducible]
def mark : {a b : FreeMonoidalCategory G₀} → (f : BinarySentence G₁ a b) → Based (V.val f)
  | _, _, .word (.gen f) => ⟨V.unit f⟩
  | _, _, .word (.sym x) => V.symHom x
  | _, _, .word (.symInv x) => V.symInv x
  | _, _, .comp f g => @Based.comp _ _ _ _ _ (V.val g) (V.val f) (mark g) (mark f)
  | _, _, .tensor f g => @Based.tensorHom' _ _ _ _ _ _ (V.val f) (V.val g) (mark f) (mark g)

attribute [local instance] mark

/-- The marked element of the bimodule of a sentence. -/
abbrev unitOf (f : BinarySentence G₁ a b) : (V.val f).carrier :=
  (V.mark f).base

/-! ### Moving elements past the marked element -/

/-- The element `x` on the left of the marked element is `y` on its right. -/
def Slides (f : BinarySentence G₁ a b) (x : (V.word a).carrier) (y : (V.word b).carrier) : Prop :=
  (V.val f).str.lsmul x (V.unitOf f) = (V.val f).str.rsmul (op y) (V.unitOf f)

variable {V}

theorem Slides.comp {f : BinarySentence G₁ b c} {g : BinarySentence G₁ a b}
    {x : (V.word a).carrier} {y : (V.word b).carrier} {z : (V.word c).carrier}
    (hg : V.Slides g x y) (hf : V.Slides f y z) : V.Slides (f.comp g) x z :=
  (congrArg (fun t => Bimodule.tmul (V.val g).str (V.val f).str t (V.unitOf f)) hg).trans
    ((Bimodule.tmul_rsmul y (V.unitOf g) (V.unitOf f)).trans
      (congrArg (Bimodule.tmul (V.val g).str (V.val f).str (V.unitOf g)) hf))

theorem Slides.tensor {f : BinarySentence G₁ a b} {g : BinarySentence G₁ c d}
    {x : (V.word a).carrier} {y : (V.word b).carrier} {z : (V.word c).carrier}
    {w : (V.word d).carrier} (hf : V.Slides f x y) (hg : V.Slides g z w) :
    V.Slides (f.tensor g) (x ⊗ₜ[k] z : (V.word a).carrier ⊗[k] (V.word c).carrier)
      (y ⊗ₜ[k] w : (V.word b).carrier ⊗[k] (V.word d).carrier) :=
  congrArg₂ (fun t u => t ⊗ₜ[k] u) hf hg

theorem Slides.one (f : BinarySentence G₁ a b) : V.Slides f 1 1 := by
  unfold Slides
  rw [map_one, op_one, map_one]

theorem companion_slides {A B : Alg2.{u} k} (e : A.carrier ≃ₐ[k] B.carrier) (x : A.carrier) :
    (companion e).str.lsmul x (1 : A.carrier) =
      (companion e).str.rsmul (op (e x)) (1 : A.carrier) :=
  show x * 1 = 1 * e.symm (e x) by rw [mul_one, one_mul, e.symm_apply_apply]

theorem companion_slides_symm {A B : Alg2.{u} k} (e : A.carrier ≃ₐ[k] B.carrier) (y : B.carrier) :
    (companion e).str.lsmul (e.symm y) (1 : A.carrier) =
      (companion e).str.rsmul (op y) (1 : A.carrier) :=
  show e.symm y * 1 = 1 * e.symm y by rw [mul_one, one_mul]

theorem slides_id (a : FreeMonoidalCategory G₀) (x : (V.word a).carrier) :
    V.Slides (.id a) x x :=
  (mul_one x).trans (one_mul x).symm

section

variable (x : (V.word a).carrier) (y : (V.word b).carrier) (z : (V.word c).carrier)

theorem slides_braid :
    V.Slides (.word (.sym (.braid a b)))
      (x ⊗ₜ[k] y : (V.word a).carrier ⊗[k] (V.word b).carrier)
      (y ⊗ₜ[k] x : (V.word b).carrier ⊗[k] (V.word a).carrier) :=
  companion_slides (A := (tensorAssociator k).tensorObj (V.word a) (V.word b))
    (B := (tensorAssociator k).tensorObj (V.word b) (V.word a))
    (Algebra.TensorProduct.comm k (V.word a).carrier (V.word b).carrier) _

theorem slides_rightUnitor :
    V.Slides (.word (.sym (.rightUnitor a))) x (x ⊗ₜ[k] (1 : k) : (V.word a).carrier ⊗[k] k) :=
  companion_slides (A := V.word a) (B := (tensorAssociator k).tensorObj (V.word a) (of k k))
    (Algebra.TensorProduct.rid k k (V.word a).carrier).symm _

theorem slides_rightUnitor_inv :
    V.Slides (.word (.symInv (.rightUnitor a))) (x ⊗ₜ[k] (1 : k) : (V.word a).carrier ⊗[k] k) x :=
  companion_slides_symm (B := V.word a) (A := (tensorAssociator k).tensorObj (V.word a) (of k k))
    (Algebra.TensorProduct.rid k k (V.word a).carrier) _

theorem slides_leftUnitor :
    V.Slides (.word (.sym (.leftUnitor a))) ((1 : k) ⊗ₜ[k] x : k ⊗[k] (V.word a).carrier) x :=
  companion_slides_symm (B := V.word a) (A := (tensorAssociator k).tensorObj (of k k) (V.word a))
    (Algebra.TensorProduct.lid k (V.word a).carrier) _

theorem slides_leftUnitor_inv :
    V.Slides (.word (.symInv (.leftUnitor a))) x ((1 : k) ⊗ₜ[k] x : k ⊗[k] (V.word a).carrier) :=
  companion_slides (A := V.word a) (B := (tensorAssociator k).tensorObj (of k k) (V.word a))
    (Algebra.TensorProduct.lid k (V.word a).carrier).symm _

theorem slides_assoc :
    V.Slides (.word (.sym (.assoc a b c)))
      ((x ⊗ₜ[k] y) ⊗ₜ[k] z :
        ((V.word a).carrier ⊗[k] (V.word b).carrier) ⊗[k] (V.word c).carrier)
      (x ⊗ₜ[k] (y ⊗ₜ[k] z) :
        (V.word a).carrier ⊗[k] ((V.word b).carrier ⊗[k] (V.word c).carrier)) :=
  companion_slides
    (A := (tensorAssociator k).tensorObj ((tensorAssociator k).tensorObj (V.word a) (V.word b))
      (V.word c))
    (B := (tensorAssociator k).tensorObj (V.word a)
      ((tensorAssociator k).tensorObj (V.word b) (V.word c)))
    (Algebra.TensorProduct.assoc k k k (V.word a).carrier (V.word b).carrier (V.word c).carrier) _

theorem slides_assoc_inv :
    V.Slides (.word (.symInv (.assoc a b c)))
      (x ⊗ₜ[k] (y ⊗ₜ[k] z) :
        (V.word a).carrier ⊗[k] ((V.word b).carrier ⊗[k] (V.word c).carrier))
      ((x ⊗ₜ[k] y) ⊗ₜ[k] z :
        ((V.word a).carrier ⊗[k] (V.word b).carrier) ⊗[k] (V.word c).carrier) :=
  companion_slides
    (B := (tensorAssociator k).tensorObj ((tensorAssociator k).tensorObj (V.word a) (V.word b))
      (V.word c))
    (A := (tensorAssociator k).tensorObj (V.word a)
      ((tensorAssociator k).tensorObj (V.word b) (V.word c)))
    (Algebra.TensorProduct.assoc k k k (V.word a).carrier (V.word b).carrier
      (V.word c).carrier).symm _

end

/-! ### Sentences whose bimodule is generated by the marked element -/

variable (V) in
/-- Every element of the bimodule is a right multiple of the marked element. -/
def RightCyclic (f : BinarySentence G₁ a b) : Prop :=
  ∀ m : (V.val f).carrier, ∃ y : (V.word b).carrier, (V.val f).str.rsmul (op y) (V.unitOf f) = m

variable (V) in
/-- Every element of the bimodule is a left multiple of the marked element. -/
def LeftCyclic (f : BinarySentence G₁ a b) : Prop :=
  ∀ m : (V.val f).carrier, ∃ x : (V.word a).carrier, (V.val f).str.lsmul x (V.unitOf f) = m

theorem exists_rsmul_comp {A B C : Alg2.{u} k} (g : A ⟶ B) (f : B ⟶ C) (x₀ : g.carrier)
    (y₀ : f.carrier) (hg : ∀ m, ∃ y : B.carrier, g.str.rsmul (op y) x₀ = m)
    (hf : ∀ m, ∃ y : C.carrier, f.str.rsmul (op y) y₀ = m) (m : (g ≫ f).carrier) :
    ∃ y : C.carrier, (g ≫ f).str.rsmul (op y) (Bimodule.tmul g.str f.str x₀ y₀) = m := by
  induction m using Bimodule.Tensor.induction_on with
  | zero => exact ⟨0, by rw [op_zero, map_zero]; rfl⟩
  | tmul x z =>
    obtain ⟨u, rfl⟩ := hg x
    obtain ⟨w, hw⟩ := hf (f.str.lsmul u z)
    exact ⟨w, (congrArg (Bimodule.tmul g.str f.str x₀) hw).trans
      (Bimodule.tmul_rsmul u x₀ z).symm⟩
  | add x z hx hz =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := hz
    exact ⟨u + w, by rw [op_add, map_add]; rfl⟩

theorem exists_rsmul_tensorHom {A B C D : Alg2.{u} k} (g : A ⟶ B) (f : C ⟶ D) (x₀ : g.carrier)
    (y₀ : f.carrier) (hg : ∀ m, ∃ y : B.carrier, g.str.rsmul (op y) x₀ = m)
    (hf : ∀ m, ∃ y : D.carrier, f.str.rsmul (op y) y₀ = m) (m : g.carrier ⊗[k] f.carrier) :
    ∃ y : B.carrier ⊗[k] D.carrier, (tensorHom g f).str.rsmul (op y) (x₀ ⊗ₜ[k] y₀) = m := by
  induction m using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [op_zero, map_zero]; rfl⟩
  | tmul x y =>
    obtain ⟨u, rfl⟩ := hg x
    obtain ⟨w, rfl⟩ := hf y
    exact ⟨u ⊗ₜ[k] w, rfl⟩
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := hy
    exact ⟨u + w, by rw [op_add, map_add]; rfl⟩

theorem exists_rsmul_companion {A B : Alg2.{u} k} (e : A.carrier ≃ₐ[k] B.carrier)
    (m : A.carrier) : ∃ y, (companion e).str.rsmul (op y) (1 : A.carrier) = m :=
  ⟨e m, show 1 * e.symm (e m) = m by rw [one_mul, e.symm_apply_apply]⟩

theorem RightCyclic.comp {f : BinarySentence G₁ b c} {g : BinarySentence G₁ a b}
    (hf : V.RightCyclic f) (hg : V.RightCyclic g) : V.RightCyclic (f.comp g) :=
  exists_rsmul_comp (V.val g) (V.val f) (V.unitOf g) (V.unitOf f) hg hf

theorem RightCyclic.tensor {f : BinarySentence G₁ a b} {g : BinarySentence G₁ c d}
    (hf : V.RightCyclic f) (hg : V.RightCyclic g) : V.RightCyclic (f.tensor g) :=
  exists_rsmul_tensorHom (V.val f) (V.val g) (V.unitOf f) (V.unitOf g) hf hg

theorem rightCyclic_sym : {a b : FreeMonoidalCategory G₀} → (x : BinaryWord₁.Symbol G₀ a b) →
    V.RightCyclic (.word (.sym x))
  | _, _, .id a => fun (m : (V.word a).carrier) => ⟨m, one_mul m⟩
  | _, _, .assoc a b c => exists_rsmul_companion
    (A := (tensorAssociator k).tensorObj ((tensorAssociator k).tensorObj (V.word a) (V.word b))
      (V.word c))
    (B := (tensorAssociator k).tensorObj (V.word a)
      ((tensorAssociator k).tensorObj (V.word b) (V.word c)))
    (Algebra.TensorProduct.assoc k k k (V.word a).carrier (V.word b).carrier (V.word c).carrier)
  | _, _, .leftUnitor a => exists_rsmul_companion
    (B := V.word a) (A := (tensorAssociator k).tensorObj (of k k) (V.word a))
    (Algebra.TensorProduct.lid k (V.word a).carrier)
  | _, _, .rightUnitor a => exists_rsmul_companion
    (A := V.word a) (B := (tensorAssociator k).tensorObj (V.word a) (of k k))
    (Algebra.TensorProduct.rid k k (V.word a).carrier).symm
  | _, _, .braid a b => exists_rsmul_companion
    (A := (tensorAssociator k).tensorObj (V.word a) (V.word b))
    (B := (tensorAssociator k).tensorObj (V.word b) (V.word a))
    (Algebra.TensorProduct.comm k (V.word a).carrier (V.word b).carrier)

theorem rightCyclic_assoc_inv : V.RightCyclic (.word (.symInv (.assoc a b c))) :=
  exists_rsmul_companion
    (B := (tensorAssociator k).tensorObj ((tensorAssociator k).tensorObj (V.word a) (V.word b))
      (V.word c))
    (A := (tensorAssociator k).tensorObj (V.word a)
      ((tensorAssociator k).tensorObj (V.word b) (V.word c)))
    (Algebra.TensorProduct.assoc k k k (V.word a).carrier (V.word b).carrier
      (V.word c).carrier).symm

theorem LeftCyclic.comp {f : BinarySentence G₁ b c} {g : BinarySentence G₁ a b}
    (hf : V.LeftCyclic f) (hg : V.LeftCyclic g) : V.LeftCyclic (f.comp g) :=
  (@Based.cyclic_comp _ _ _ _ _ (V.val g) (V.val f) (V.mark g) (V.mark f) ⟨hg⟩ ⟨hf⟩).exists_lsmul

theorem LeftCyclic.tensor {f : BinarySentence G₁ a b} {g : BinarySentence G₁ c d}
    (hf : V.LeftCyclic f) (hg : V.LeftCyclic g) : V.LeftCyclic (f.tensor g) :=
  (@Based.cyclic_tensorHom' _ _ _ _ _ _ (V.val f) (V.val g) (V.mark f) (V.mark g) ⟨hf⟩
    ⟨hg⟩).exists_lsmul

theorem leftCyclic_sym : {a b : FreeMonoidalCategory G₀} → (x : BinaryWord₁.Symbol G₀ a b) →
    V.LeftCyclic (.word (.sym x))
  | _, _, .id a => (Based.cyclic_id (V.word a)).exists_lsmul
  | _, _, .assoc a b c => (Based.cyclic_assocApp (V.word a) (V.word b) (V.word c)).exists_lsmul
  | _, _, .leftUnitor a => (Based.cyclic_lApp (V.word a)).exists_lsmul
  | _, _, .rightUnitor a => (Based.cyclic_companion
      (A := V.word a) (B := (tensorAssociator k).tensorObj (V.word a) (of k k))
    (Algebra.TensorProduct.rid k k (V.word a).carrier).symm).exists_lsmul
  | _, _, .braid a b => (Based.cyclic_bApp (V.word a) (V.word b)).exists_lsmul

theorem leftCyclic_rightUnitor_inv : V.LeftCyclic (.word (.symInv (.rightUnitor a))) :=
  (Based.cyclic_rApp (V.word a)).exists_lsmul

/-! ### Elements with the same product with the marked element -/

variable (V) in
/-- Two elements agree on the right of the marked element. -/
def SameRight (f : BinarySentence G₁ a b) (y y' : (V.word b).carrier) : Prop :=
  (V.val f).str.rsmul (op y) (V.unitOf f) = (V.val f).str.rsmul (op y') (V.unitOf f)

variable (V) in
/-- Two elements agree on the left of the marked element. -/
def SameLeft (f : BinarySentence G₁ a b) (x x' : (V.word a).carrier) : Prop :=
  (V.val f).str.lsmul x (V.unitOf f) = (V.val f).str.lsmul x' (V.unitOf f)

theorem SameRight.comp {f : BinarySentence G₁ b c} {g : BinarySentence G₁ a b}
    {y y' : (V.word b).carrier} {z z' : (V.word c).carrier} (hg : V.SameRight g y y')
    (h : V.Slides f y z) (h' : V.Slides f y' z') : V.SameRight (f.comp g) z z' := by
  have key : ∀ {y : (V.word b).carrier} {z : (V.word c).carrier}, V.Slides f y z →
      (V.val (f.comp g)).str.rsmul (op z) (V.unitOf (f.comp g)) =
        Bimodule.tmul (V.val g).str (V.val f).str
          ((V.val g).str.rsmul (op y) (V.unitOf g)) (V.unitOf f) := fun {y _} hy =>
    (congrArg (Bimodule.tmul (V.val g).str (V.val f).str (V.unitOf g)) hy.symm).trans
      (Bimodule.tmul_rsmul y (V.unitOf g) (V.unitOf f)).symm
  exact (key h).trans ((congrArg
    (fun t => Bimodule.tmul (V.val g).str (V.val f).str t (V.unitOf f)) hg).trans (key h').symm)

theorem SameRight.precomp {f : BinarySentence G₁ b c} {z z' : (V.word c).carrier}
    (h : V.SameRight f z z') (g : BinarySentence G₁ a b) : V.SameRight (f.comp g) z z' :=
  congrArg (Bimodule.tmul (V.val g).str (V.val f).str (V.unitOf g)) h

theorem SameRight.tensor {f : BinarySentence G₁ a b} {g : BinarySentence G₁ c d}
    {y y' : (V.word b).carrier} (h : V.SameRight f y y') (z : (V.word d).carrier) :
    V.SameRight (f.tensor g) (y ⊗ₜ[k] z : (V.word b).carrier ⊗[k] (V.word d).carrier)
      (y' ⊗ₜ[k] z : (V.word b).carrier ⊗[k] (V.word d).carrier) :=
  congrArg (fun t => t ⊗ₜ[k] (V.val g).str.rsmul (op z) (V.unitOf g)) h

theorem SameLeft.comp {f : BinarySentence G₁ b c} {g : BinarySentence G₁ a b}
    {x x' : (V.word a).carrier} {y y' : (V.word b).carrier} (hf : V.SameLeft f y y')
    (h : V.Slides g x y) (h' : V.Slides g x' y') : V.SameLeft (f.comp g) x x' := by
  have key : ∀ {x : (V.word a).carrier} {y : (V.word b).carrier}, V.Slides g x y →
      (V.val (f.comp g)).str.lsmul x (V.unitOf (f.comp g)) =
        Bimodule.tmul (V.val g).str (V.val f).str (V.unitOf g)
          ((V.val f).str.lsmul y (V.unitOf f)) := fun {_ y} hy =>
    (congrArg (fun t => Bimodule.tmul (V.val g).str (V.val f).str t (V.unitOf f)) hy).trans
      (Bimodule.tmul_rsmul y (V.unitOf g) (V.unitOf f))
  exact (key h).trans ((congrArg
    (Bimodule.tmul (V.val g).str (V.val f).str (V.unitOf g)) hf).trans (key h').symm)

theorem SameLeft.postcomp {g : BinarySentence G₁ a b} {x x' : (V.word a).carrier}
    (h : V.SameLeft g x x') (f : BinarySentence G₁ b c) : V.SameLeft (f.comp g) x x' :=
  congrArg (fun t => Bimodule.tmul (V.val g).str (V.val f).str t (V.unitOf f)) h

theorem SameLeft.tensor {f : BinarySentence G₁ a b} {g : BinarySentence G₁ c d}
    {x x' : (V.word a).carrier} (h : V.SameLeft f x x') (z : (V.word c).carrier) :
    V.SameLeft (f.tensor g) (x ⊗ₜ[k] z : (V.word a).carrier ⊗[k] (V.word c).carrier)
      (x' ⊗ₜ[k] z : (V.word a).carrier ⊗[k] (V.word c).carrier) :=
  congrArg (fun t => t ⊗ₜ[k] (V.val g).str.lsmul z (V.unitOf g)) h

/-! ### Isomorphisms that follow the marked element -/

variable (V) in
/-- An isomorphism from the bimodule of a sentence that carries the marked element to `x`. -/
structure Rep (f : BinarySentence G₁ a b) (F : V.word a ⟶ V.word b) (x : F.carrier) where
  /-- The isomorphism. -/
  iso : V.val f ≅ F
  map : iso.hom (V.unitOf f) = x

namespace Rep

/-- The identity. -/
def refl (f : BinarySentence G₁ a b) : V.Rep f (V.val f) (V.unitOf f) :=
  ⟨Iso.refl _, rfl⟩

/-- Composition with an isomorphism of bimodules. -/
def trans {f : BinarySentence G₁ a b} {F G : V.word a ⟶ V.word b} {x : F.carrier} {y : G.carrier}
    (φ : V.Rep f F x) (e : F ≅ G) (h : e.hom x = y) : V.Rep f G y :=
  ⟨φ.iso ≪≫ e, (congrArg e.hom φ.map).trans h⟩

/-- Horizontal composition. -/
def comp {f : BinarySentence G₁ b c} {g : BinarySentence G₁ a b} {F : V.word b ⟶ V.word c}
    {G : V.word a ⟶ V.word b} {x : F.carrier} {y : G.carrier} (φ : V.Rep f F x) (ψ : V.Rep g G y) :
    V.Rep (f.comp g) (G ≫ F) (Bimodule.tmul G.str F.str y x) :=
  ⟨whiskerRightIso ψ.iso (V.val f) ≪≫ whiskerLeftIso G φ.iso,
    congrArg₂ (fun t u => Bimodule.tmul G.str F.str t u) ψ.map φ.map⟩

/-- Tensor product. -/
def tensor {f : BinarySentence G₁ a b} {g : BinarySentence G₁ c d} {F : V.word a ⟶ V.word b}
    {G : V.word c ⟶ V.word d} {x : F.carrier} {y : G.carrier} (φ : V.Rep f F x) (ψ : V.Rep g G y) :
    V.Rep (f.tensor g) ((tensorAssociator k).tensorHom F G)
      (x ⊗ₜ[k] y : F.carrier ⊗[k] G.carrier) :=
  ⟨(tensorAssociator k).tensorHomIso φ.iso ψ.iso, congrArg₂ (fun t u => t ⊗ₜ[k] u) φ.map ψ.map⟩

end Rep

/-! ### Structure 2-cells carry marked elements to marked elements -/

section Coherence

/-- The companion of the inverse right unitor is marked by the unit. -/
@[reducible]
def basedRInv (A : Alg2.{u} k) : Based ((tensorUnit k).rInvApp A) :=
  Based.companion _

attribute [local instance] basedRInv

/-- The naturality of the inverse right unitor, with the structure of the bicategory in its type. -/
def rInvNat {A B : Alg2.{u} k} (M : A ⟶ B) : M ≫ (tensorUnit k).rInvApp B ≅
    (tensorUnit k).rInvApp A ≫ (tensorAssociator k).tensorHom M (𝟙 (tensorUnit k).unit) :=
  rightInvNat M

/-- The counit of the right unitor, with the structure of the bicategory in its type. -/
def rCounit (A : Alg2.{u} k) : (tensorUnit k).rInvApp A ≫ (tensorUnit k).rApp A ≅ 𝟙 A :=
  rightCounitIso A

/-- The unit of the right unitor, with the structure of the bicategory in its type. -/
def rUnit (A : Alg2.{u} k) : 𝟙 ((tensorAssociator k).tensorObj A (tensorUnit k).unit) ≅
    (tensorUnit k).rApp A ≫ (tensorUnit k).rInvApp A :=
  rightUnitIso A

theorem preserves_rInvNat {A B : Alg2.{u} k} (M : A ⟶ B) [Based M] :
    Preserves (rInvNat M).hom :=
  ⟨rightInvNat_apply M Based.base⟩

theorem preserves_rCounit (A : Alg2.{u} k) : Preserves (rCounit A).hom :=
  Preserves.transportCounit (A := (tensorAssociator k).tensorObj A (tensorUnit k).unit) (B := A)
    (Algebra.TensorProduct.rid k k A.carrier)

theorem preserves_rUnit (A : Alg2.{u} k) : Preserves (rUnit A).hom :=
  Preserves.transportUnit (A := (tensorAssociator k).tensorObj A (tensorUnit k).unit) (B := A)
    (Algebra.TensorProduct.rid k k A.carrier)

attribute [local instance] preserves_rInvNat preserves_rCounit preserves_rUnit

theorem preserves_middleUnitorIso (A B : Alg2.{u} k) :
    Preserves (f := (tensorAssociator k).tensorHom ((tensorUnit k).rInvApp A) (𝟙 B) ≫
        (tensorAssociator k).assocApp A (tensorUnit k).unit B ≫
          (tensorAssociator k).tensorHom (𝟙 A) ((tensorUnit k).lApp B))
      (g := 𝟙 ((tensorAssociator k).tensorObj A B)) ((symMonBicat k).middleUnitorIso A B).hom := by
  show Preserves (whiskerLeftIso _ ((Alg2.twoUnitors k).middleApp A B) ≪≫
    Bicategory.tensorator (tensorAssociator k).tensor ((tensorUnit k).rInvApp A)
      ((tensorUnit k).rApp A) (𝟙 B) (𝟙 B) ≪≫
    (tensorAssociator k).tensorHomIso (rCounit A) (λ_ (𝟙 B)) ≪≫
    (tensorAssociator k).tensorIdIso A B).hom
  infer_instance

theorem preserves_rightUnitorIso₂ (A B : Alg2.{u} k) :
    Preserves (f := (tensorAssociator k).tensorHom (𝟙 A) ((tensorUnit k).rInvApp B))
      (g := (tensorUnit k).rInvApp ((tensorAssociator k).tensorObj A B) ≫
        (tensorAssociator k).assocApp A B (tensorUnit k).unit)
      ((symMonBicat k).rightUnitorIso₂ A B).hom := by
  show Preserves ((λ_ _).symm ≪≫
    whiskerRightIso (rCounit ((tensorAssociator k).tensorObj A B)).symm _ ≪≫
    whiskerRightIso (whiskerLeftIso ((tensorUnit k).rInvApp ((tensorAssociator k).tensorObj A B))
      ((Alg2.twoUnitors k).rightApp A B).symm) _ ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso _ (α_ _ _ _ ≪≫
      whiskerLeftIso _ (tensorator (tensorAssociator k).tensor (𝟙 A) (𝟙 A) ((tensorUnit k).rApp B)
          ((tensorUnit k).rInvApp B) ≪≫
        (tensorAssociator k).tensorHomIso (λ_ (𝟙 A)) (rUnit B).symm ≪≫
        (tensorAssociator k).tensorIdIso A
          ((tensorAssociator k).tensorObj B (tensorUnit k).unit)) ≪≫
      ρ_ _)).hom
  infer_instance

theorem preserves_evalSymbolUnit : {a b : FreeMonoidalCategory G₀} →
    (x : BinaryWord₁.Symbol G₀ a b) →
    Preserves (f := 𝟙 (V.word a)) (g := V.val (.word (.sym x)) ≫ V.val (.word (.symInv x)))
      ((symMonBicat k).evalSymbolUnit V.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) x).hom
  | _, _, .id a => Preserves.trans (Iso.refl (𝟙 (V.word a))) (λ_ (𝟙 (V.word a))).symm
  | _, _, .assoc a b c => Preserves.assocUnitIso (V.word a) (V.word b) (V.word c)
  | _, _, .leftUnitor a => Preserves.transportUnit
      (A := (tensorAssociator k).tensorObj (tensorUnit k).unit (V.word a)) (B := V.word a)
      (Algebra.TensorProduct.lid k (V.word a).carrier)
  | _, _, .rightUnitor a => Preserves.symm (rCounit (V.word a))
  | _, _, .braid a b => Preserves.transportUnit
      (A := (tensorAssociator k).tensorObj (V.word a) (V.word b))
      (B := (tensorAssociator k).tensorObj (V.word b) (V.word a))
      (Algebra.TensorProduct.comm k (V.word a).carrier (V.word b).carrier)

theorem preserves_evalSymbolCounit : {a b : FreeMonoidalCategory G₀} →
    (x : BinaryWord₁.Symbol G₀ a b) →
    Preserves (g := 𝟙 (V.word b)) (f := V.val (.word (.symInv x)) ≫ V.val (.word (.sym x)))
      ((symMonBicat k).evalSymbolCounit V.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) x).hom
  | _, _, .id a => Preserves.trans (ρ_ (𝟙 (V.word a))) (Iso.refl (𝟙 (V.word a))).symm
  | _, _, .assoc a b c => Preserves.assocCounitIso (V.word a) (V.word b) (V.word c)
  | _, _, .leftUnitor a => Preserves.transportCounit
      (A := (tensorAssociator k).tensorObj (tensorUnit k).unit (V.word a)) (B := V.word a)
      (Algebra.TensorProduct.lid k (V.word a).carrier)
  | _, _, .rightUnitor a => Preserves.symm (rUnit (V.word a))
  | _, _, .braid a b => Preserves.bCounitIso (V.word a) (V.word b)

set_option maxHeartbeats 400000 in
-- the values of the symbols are compared one by one
/-- The structure 2-cells carry marked elements to marked elements. -/
theorem preserves_evalSymbol₂ : {a b : FreeMonoidalCategory G₀} → {f g : BinarySentence G₁ a b} →
    (x : BinaryWord₂.Symbol G₁ f g) →
    Preserves (f := V.val f) (g := V.val g) ((symMonBicat k).evalSymbol₂ V.obj V.hom x).hom
  | _, _, _, _, .id f => Preserves.refl (f := V.val f)
  | _, _, _, _, .assocComp f f' f'' => Preserves.symm (α_ (V.val f'') (V.val f') (V.val f))
  | _, _, _, _, .rightUnitComp f => Preserves.leftUnitor (V.val f)
  | _, _, _, _, .leftUnitComp f => Preserves.rightUnitor (V.val f)
  | _, _, _, _, .unit x => preserves_evalSymbolUnit x
  | _, _, _, _, .counit x => preserves_evalSymbolCounit x
  | _, _, _, _, .tensorator f g f' g' =>
    Preserves.tensorator (V.val f') (V.val f) (V.val g') (V.val g)
  | _, _, _, _, .tensorUnit a a' =>
    Preserves.symm ((tensorAssociator k).tensorIdIso (V.word a) (V.word a'))
  | _, _, _, _, .assocNat f g h =>
    Preserves.symm ((tensorAssociator k).assocNat (V.val f) (V.val g) (V.val h))
  | _, _, _, _, .leftUnitNat f => Preserves.symm ((tensorUnit k).lNat (V.val f))
  | _, _, _, _, .rightUnitNat f => Preserves.symm (rInvNat (V.val f))
  | _, _, _, _, .braidNat f g => Preserves.symm ((braiding k).bNat (V.val f) (V.val g))
  | _, _, _, _, .pentagonator a b c d =>
    Preserves.pentagonator_app (V.word a) (V.word b) (V.word c) (V.word d)
  | _, _, _, _, .middleUnitor a b => preserves_middleUnitorIso _ _
  | _, _, _, _, .leftUnitor₂ a b =>
    Preserves.symm ((Alg2.twoUnitors k).leftApp (V.word a) (V.word b))
  | _, _, _, _, .rightUnitor₂ a b => preserves_rightUnitorIso₂ _ _
  | _, _, _, _, .hexR a b c => Preserves.hexagonators_hexR (V.word a) (V.word b) (V.word c)
  | _, _, _, _, .hexS a b c => Preserves.hexagonators_hexS (V.word a) (V.word b) (V.word c)
  | _, _, _, _, .syllepsis a b =>
    Preserves.symm ((Alg2.syllepsis k).fullTwistIso (V.word a) (V.word b))

end Coherence

/-! ### The value of a paragraph at the marked element -/

variable {G₂ : ∀ {a b : FreeMonoidalCategory G₀},
    BinarySentence G₁ a b → BinarySentence G₁ a b → Type v}
  (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (V.val f ⟶ V.val g))

/-- The map of bimodules of a paragraph. -/
abbrev cell {f g : BinarySentence G₁ a b} (p : Paragraph @G₂ f g) : V.val f ⟶ V.val g :=
  (symMonBicat k).evalParagraph V.obj V.hom t p

theorem cell_append {f g h : BinarySentence G₁ a b} (p : Paragraph @G₂ g h)
    (q : Paragraph @G₂ f g) : cell t (p.append q) = cell t q ≫ cell t p :=
  (symMonBicat k).evalParagraph_append V.obj V.hom t p q

/-- The map of the paragraph carries the marked element to the marked element. -/
def Keeps {f g : BinarySentence G₁ a b} (p : Paragraph @G₂ f g) : Prop :=
  cell t p (V.unitOf f) = V.unitOf g

/-- The map of the paragraph carries the marked element to the sum of its multiples by `x i` on
the left and `y i` on the right. -/
def Carries {ι : Type*} [Fintype ι] {f g : BinarySentence G₁ a b} (p : Paragraph @G₂ f g)
    (x : ι → (V.word a).carrier) (y : ι → (V.word b).carrier) : Prop :=
  cell t p (V.unitOf f) =
    ∑ i, (V.val g).str.lsmul (x i) ((V.val g).str.rsmul (op (y i)) (V.unitOf g))

variable {t}

theorem cell_eq_of_rightCyclic {f g : BinarySentence G₁ a b} {p q : Paragraph @G₂ f g}
    (hf : V.RightCyclic f) (h : cell t p (V.unitOf f) = cell t q (V.unitOf f)) :
    cell t p = cell t q :=
  hom₂_ext_apply fun m => by
    obtain ⟨y, rfl⟩ := hf m
    rw [map_rsmul, map_rsmul, h]

theorem cell_eq_of_leftCyclic {f g : BinarySentence G₁ a b} {p q : Paragraph @G₂ f g}
    (hf : V.LeftCyclic f) (h : cell t p (V.unitOf f) = cell t q (V.unitOf f)) :
    cell t p = cell t q :=
  hom₂_ext_apply fun m => by
    obtain ⟨y, rfl⟩ := hf m
    rw [map_lsmul, map_lsmul, h]

theorem Keeps.append {f g h : BinarySentence G₁ a b} {p : Paragraph @G₂ g h}
    {q : Paragraph @G₂ f g} (hp : Keeps t p) (hq : Keeps t q) : Keeps t (p.append q) :=
  (congrArg (fun r : V.val f ⟶ V.val h => r (V.unitOf f)) (cell_append t p q)).trans
    ((congrArg (cell t p) hq).trans hp)

theorem Keeps.hcomp {f g : BinarySentence G₁ b c} {f' g' : BinarySentence G₁ a b}
    {p : Paragraph @G₂ f g} {q : Paragraph @G₂ f' g'} (hp : Keeps t p) (hq : Keeps t q) :
    Keeps t (.hcomp p q) :=
  congrArg₂ (fun r s => Bimodule.tmul (V.val g').str (V.val g).str r s) hq hp

theorem Keeps.tensor {f g : BinarySentence G₁ a b} {f' g' : BinarySentence G₁ c d}
    {p : Paragraph @G₂ f g} {q : Paragraph @G₂ f' g'} (hp : Keeps t p) (hq : Keeps t q) :
    Keeps t (.tensor p q) :=
  congrArg₂ (fun r s => r ⊗ₜ[k] s) hp hq

theorem keeps_sym {f g : BinarySentence G₁ a b} (x : BinaryWord₂.Symbol G₁ f g) :
    Keeps t (.ofSym x) :=
  (preserves_evalSymbol₂ x).map_base

theorem keeps_symInv {f g : BinarySentence G₁ a b} (x : BinaryWord₂.Symbol G₁ f g) :
    Keeps t (.ofSymInv x) :=
  (@Preserves.inv _ _ _ _ _ _ _ _ _ (preserves_evalSymbol₂ x)).map_base

/-- Coherence paragraphs keep the marked elements. -/
theorem keeps_of_isCoherence {f g : BinarySentence G₁ a b} (p : Paragraph @G₂ f g)
    (hp : p.IsCoherence) : Keeps t p :=
  Paragraph.rec
    (motive_1 := fun _ _ x => (Paragraph.single x).IsCoherence → Keeps t (.single x))
    (motive_2 := fun _ _ p => p.IsCoherence → Keeps t p)
    (fun e he => by
      cases e with
      | gen e => exact (he : False).elim
      | sym x => exact keeps_sym x
      | symInv x => exact keeps_symInv x)
    (fun _ _ ihp ihp' h => (ihp (And.left h)).hcomp (ihp' (And.right h)))
    (fun _ _ ihp ihp' h => (ihp (And.left h)).tensor (ihp' (And.right h)))
    (fun _ ih h => ih h)
    (fun x _ ihx ihp hc => (ihx (And.left hc)).append (p := .single x) (ihp (And.right hc))) p hp

section Sums

variable {ι : Type*} [Fintype ι]

theorem sum_tmul {A B C : Alg2.{u} k} (g : A ⟶ B) (h : B ⟶ C) (m : g.carrier) (n : h.carrier)
    (x : ι → A.carrier) (y : ι → B.carrier) (z : ι → C.carrier)
    (hs : ∀ i, h.str.lsmul (y i) n = h.str.rsmul (op (z i)) n) :
    Bimodule.tmul g.str h.str (∑ i, g.str.lsmul (x i) (g.str.rsmul (op (y i)) m)) n =
      ∑ i, (g ≫ h).str.lsmul (x i)
        ((g ≫ h).str.rsmul (op (z i)) (Bimodule.tmul g.str h.str m n)) := by
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [g.str.lsmul_rsmul]
  exact (Bimodule.tmul_rsmul (y i) (g.str.lsmul (x i) m) n).trans
    (congrArg (Bimodule.tmul g.str h.str (g.str.lsmul (x i) m)) (hs i))

theorem tmul_sum {A B C : Alg2.{u} k} (g : A ⟶ B) (h : B ⟶ C) (m : g.carrier) (n : h.carrier)
    (w : ι → A.carrier) (x : ι → B.carrier) (y : ι → C.carrier)
    (hs : ∀ i, g.str.lsmul (w i) m = g.str.rsmul (op (x i)) m) :
    Bimodule.tmul g.str h.str m (∑ i, h.str.lsmul (x i) (h.str.rsmul (op (y i)) n)) =
      ∑ i, (g ≫ h).str.lsmul (w i)
        ((g ≫ h).str.rsmul (op (y i)) (Bimodule.tmul g.str h.str m n)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Bimodule.tmul_rsmul (x i) m (h.str.rsmul (op (y i)) n)).symm.trans
    (congrArg (fun r => Bimodule.tmul g.str h.str r (h.str.rsmul (op (y i)) n)) (hs i).symm)

theorem apply_sum {A B : Alg2.{u} k} {g h : A ⟶ B} (θ : g ⟶ h) (m : g.carrier)
    (x : ι → A.carrier) (y : ι → B.carrier) :
    θ (∑ i, g.str.lsmul (x i) (g.str.rsmul (op (y i)) m)) =
      ∑ i, h.str.lsmul (x i) (h.str.rsmul (op (y i)) (θ m)) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_lsmul, map_rsmul]

theorem sum_tensor {A B C D : Alg2.{u} k} (g : A ⟶ B) (h : C ⟶ D) (m : g.carrier)
    (n : h.carrier) (x : ι → A.carrier) (y : ι → B.carrier) :
    (∑ i, g.str.lsmul (x i) (g.str.rsmul (op (y i)) m)) ⊗ₜ[k] n =
      ∑ i, (tensorHom g h).str.lsmul (x i ⊗ₜ[k] (1 : C.carrier))
        ((tensorHom g h).str.rsmul (op (y i ⊗ₜ[k] (1 : D.carrier))) (m ⊗ₜ[k] n)) := by
  rw [TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  show _ = g.str.lsmul (x i) (g.str.rsmul (op (y i)) m) ⊗ₜ[k]
    h.str.lsmul 1 (h.str.rsmul (op 1) n)
  rw [op_one, map_one, map_one]
  rfl

theorem tensor_sum {A B C D : Alg2.{u} k} (g : A ⟶ B) (h : C ⟶ D) (m : g.carrier)
    (n : h.carrier) (x : ι → C.carrier) (y : ι → D.carrier) :
    m ⊗ₜ[k] (∑ i, h.str.lsmul (x i) (h.str.rsmul (op (y i)) n)) =
      ∑ i, (tensorHom g h).str.lsmul ((1 : A.carrier) ⊗ₜ[k] x i)
        ((tensorHom g h).str.rsmul (op ((1 : B.carrier) ⊗ₜ[k] y i)) (m ⊗ₜ[k] n)) := by
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show _ = g.str.lsmul 1 (g.str.rsmul (op 1) m) ⊗ₜ[k]
    h.str.lsmul (x i) (h.str.rsmul (op (y i)) n)
  rw [op_one, map_one, map_one]
  rfl

theorem Carries.whiskerLeft {f g : BinarySentence G₁ a b} {p : Paragraph @G₂ f g}
    {x : ι → (V.word a).carrier} {y : ι → (V.word b).carrier} {z : ι → (V.word c).carrier}
    (hp : Carries t p x y) {h : BinarySentence G₁ b c} (hs : ∀ i, V.Slides h (y i) (z i)) :
    Carries t (.whiskerLeft h p) x z :=
  (congrArg (fun r => Bimodule.tmul (V.val g).str (V.val h).str r (V.unitOf h)) hp).trans
    (sum_tmul (V.val g) (V.val h) (V.unitOf g) (V.unitOf h) x y z hs)

theorem Carries.whiskerRight {f g : BinarySentence G₁ b c} {p : Paragraph @G₂ f g}
    {w : ι → (V.word a).carrier} {x : ι → (V.word b).carrier} {y : ι → (V.word c).carrier}
    (hp : Carries t p x y) {h : BinarySentence G₁ a b} (hs : ∀ i, V.Slides h (w i) (x i)) :
    Carries t (.whiskerRight p h) w y :=
  (congrArg (Bimodule.tmul (V.val h).str (V.val g).str (V.unitOf h)) hp).trans
    (tmul_sum (V.val h) (V.val g) (V.unitOf h) (V.unitOf g) w x y hs)

theorem Keeps.append_carries {f g h : BinarySentence G₁ a b} {p : Paragraph @G₂ g h}
    {q : Paragraph @G₂ f g} {x : ι → (V.word a).carrier} {y : ι → (V.word b).carrier}
    (hp : Keeps t p) (hq : Carries t q x y) : Carries t (p.append q) x y :=
  (congrArg (fun r : V.val f ⟶ V.val h => r (V.unitOf f)) (cell_append t p q)).trans
    ((congrArg (cell t p) hq).trans ((apply_sum (cell t p) (V.unitOf g) x y).trans
      (Finset.sum_congr rfl fun i _ => congrArg
        (fun r => (V.val h).str.lsmul (x i) ((V.val h).str.rsmul (op (y i)) r)) hp)))

theorem Carries.append_keeps {f g h : BinarySentence G₁ a b} {p : Paragraph @G₂ g h}
    {q : Paragraph @G₂ f g} {x : ι → (V.word a).carrier} {y : ι → (V.word b).carrier}
    (hp : Carries t p x y) (hq : Keeps t q) : Carries t (p.append q) x y :=
  (congrArg (fun r : V.val f ⟶ V.val h => r (V.unitOf f)) (cell_append t p q)).trans
    ((congrArg (cell t p) hq).trans hp)

theorem Carries.keeps {f g : BinarySentence G₁ a b} {p : Paragraph @G₂ f g}
    {y : (V.word b).carrier} (hp : Carries t p (fun _ : Unit => 1) fun _ => y)
    (hy : V.SameRight g y 1) : Keeps t p :=
  hp.trans <| (Fintype.sum_unique _).trans <| by
    rw [map_one]
    exact hy.trans (by rw [op_one, map_one]; rfl)

theorem Carries.tensor_id {f g : BinarySentence G₁ a b} {p : Paragraph @G₂ f g}
    {x : ι → (V.word a).carrier} {y : ι → (V.word b).carrier} (hp : Carries t p x y)
    (h : BinarySentence G₁ c d) :
    Carries t (.tensor p (.idCell h))
      (fun i => (x i ⊗ₜ[k] 1 : (V.word a).carrier ⊗[k] (V.word c).carrier))
      (fun i => (y i ⊗ₜ[k] 1 : (V.word b).carrier ⊗[k] (V.word d).carrier)) :=
  (congrArg (fun r => r ⊗ₜ[k] V.unitOf h) hp).trans
    (sum_tensor (V.val g) (V.val h) (V.unitOf g) (V.unitOf h) x y)

theorem Carries.id_tensor {f g : BinarySentence G₁ a b} {p : Paragraph @G₂ f g}
    {x : ι → (V.word a).carrier} {y : ι → (V.word b).carrier} (hp : Carries t p x y)
    (h : BinarySentence G₁ c d) :
    Carries t (.tensor (.idCell h) p)
      (fun i => (1 ⊗ₜ[k] x i : (V.word c).carrier ⊗[k] (V.word a).carrier))
      (fun i => (1 ⊗ₜ[k] y i : (V.word d).carrier ⊗[k] (V.word b).carrier)) :=
  (congrArg (fun r => V.unitOf h ⊗ₜ[k] r) hp).trans
    (tensor_sum (V.val h) (V.val g) (V.unitOf h) (V.unitOf g) x y)

theorem act_eq_right {A B : Alg2.{u} k} (f : A ⟶ B) {m : f.carrier} {x : A.carrier}
    {y z w : B.carrier} (hs : f.str.lsmul x m = f.str.rsmul (op z) m)
    (hr : f.str.rsmul (op (z * y)) m = f.str.rsmul (op w) m) :
    f.str.lsmul x (f.str.rsmul (op y) m) = f.str.lsmul 1 (f.str.rsmul (op w) m) := by
  rw [map_one, f.str.lsmul_rsmul, hs, ← hr, op_mul, map_mul]
  rfl

theorem act_eq_left {A B : Alg2.{u} k} (f : A ⟶ B) {m : f.carrier} {x z w : A.carrier}
    {y : B.carrier} (hs : f.str.lsmul z m = f.str.rsmul (op y) m)
    (hl : f.str.lsmul (x * z) m = f.str.lsmul w m) :
    f.str.lsmul x (f.str.rsmul (op y) m) = f.str.lsmul w (f.str.rsmul (op 1) m) := by
  rw [op_one, map_one, ← hs]
  exact (LinearMap.congr_fun (map_mul f.str.lsmul x z) m).symm.trans hl

end Sums

/-! ### Cusp flips -/

section Flips

variable (a b : FreeMonoidalCategory G₀)

/-- A cup on the last two of three points. -/
abbrev cupOnLast (c : BinarySentence G₁ .unit (b.tensor a)) :
    BinarySentence G₁ a ((a.tensor b).tensor a) :=
  (BinarySentence.word (.symInv (.assoc a b a))).comp <|
    ((BinarySentence.id a).tensor c).comp <| .word (.sym (.rightUnitor a))

/-- A cup on the first two of three points. -/
abbrev cupOnFirst (c : BinarySentence G₁ .unit (a.tensor b)) :
    BinarySentence G₁ a (a.tensor (b.tensor a)) :=
  (BinarySentence.word (.sym (.assoc a b a))).comp <|
    (c.tensor (.id a)).comp (.word (.symInv (.leftUnitor a)))

/-- A 1-morphism on the last two of three points. -/
abbrev lastSlot (h : BinarySentence G₁ (b.tensor a) (b.tensor a)) :
    BinarySentence G₁ (a.tensor (b.tensor a)) ((a.tensor b).tensor a) :=
  (BinarySentence.word (.symInv (.assoc a b a))).comp ((BinarySentence.id a).tensor h)

variable {a b} {ι : Type*} [Fintype ι] {e : ι → (V.word a).carrier} {e' : ι → (V.word b).carrier}
  {l : BinarySentence G₁ (a.tensor b) (a.tensor b)}
  {l' : BinarySentence G₁ (b.tensor a) (b.tensor a)} {z : BinarySentence G₁ a a}
  {σ : Paragraph @G₂ (.id (a.tensor b)) l} {τ : Paragraph @G₂ l' (.id (b.tensor a))}
  {ζ : Paragraph @G₂ z (.id a)} {ζ' : Paragraph @G₂ (.id a) z}

/-- The cusp flip at a cup. -/
theorem cell_eq_of_flip_cup {c : BinarySentence G₁ .unit (b.tensor a)}
    {c' : BinarySentence G₁ .unit (a.tensor b)}
    {φ : Paragraph @G₂ (((l.tensor (.id a)).comp (cupOnLast a b c)).comp (.id a))
      (((lastSlot a b (.id (b.tensor a))).comp (cupOnFirst a b c')).comp z)}
    {ψ : Paragraph @G₂ ((((BinarySentence.id (a.tensor b)).tensor (.id a)).comp
        (cupOnLast a b c)).comp z)
      (((lastSlot a b l').comp (cupOnFirst a b c')).comp (.id a))}
    (hc : V.RightCyclic c) (hc' : ∀ i, V.SameRight c'
      (e i ⊗ₜ[k] 1 : (V.word a).carrier ⊗[k] (V.word b).carrier)
      (1 ⊗ₜ[k] e' i : (V.word a).carrier ⊗[k] (V.word b).carrier))
    (hσ : Carries t σ (fun i => (e i ⊗ₜ[k] 1 : (V.word a).carrier ⊗[k] (V.word b).carrier))
      (fun i => (e i ⊗ₜ[k] 1 : (V.word a).carrier ⊗[k] (V.word b).carrier)))
    (hτ : Carries t τ (fun _ => (1 : (V.word b).carrier ⊗[k] (V.word a).carrier))
      (fun i => (e' i ⊗ₜ[k] e i : (V.word b).carrier ⊗[k] (V.word a).carrier)))
    (hζ : Keeps t ζ) (hζ' : Keeps t ζ') (hφ : Keeps t φ) (hψ : Keeps t ψ) :
    cell t ((Paragraph.whiskerLeft _ ζ).append <| φ.append <|
        .whiskerRight (.whiskerRight (σ.tensor (.idCell (.id a))) (cupOnLast a b c)) _) =
      cell t ((Paragraph.whiskerRight (.whiskerRight
          (.whiskerLeft _ (.tensor (.idCell (.id a)) τ)) (cupOnFirst a b c')) _).append <|
        ψ.append <| .whiskerLeft _ ζ') := by
  refine cell_eq_of_rightCyclic
    ((((rightCyclic_sym (.id _)).tensor (rightCyclic_sym (.id _))).comp
      (rightCyclic_assoc_inv.comp (((rightCyclic_sym (.id _)).tensor hc).comp
        (rightCyclic_sym (.rightUnitor _))))).comp (rightCyclic_sym (.id _))) ?_
  have h₁ := ((keeps_sym (t := t) (.id _)).hcomp hζ).append_carries (hφ.append_carries
    (((hσ.tensor_id (.id a)).whiskerRight fun i =>
      ((slides_rightUnitor (e i)).comp ((slides_id a (e i)).tensor (Slides.one c))).comp
        (slides_assoc_inv (e i) 1 1)).whiskerRight fun i => slides_id a (e i)))
  have h₂ := ((((hτ.id_tensor (.id a)).whiskerLeft
    fun i => slides_assoc_inv (1 : (V.word a).carrier) (e' i) (e i)).whiskerRight
      fun i => Slides.one (cupOnFirst a b c')).whiskerRight
        fun i => Slides.one (.id a)).append_keeps (hψ.append ((keeps_sym (.id _)).hcomp hζ'))
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  refine Finset.sum_congr rfl fun i _ => ?_
  have last (x : (V.word a).carrier) (y : (V.word b).carrier) (w : (V.word a).carrier) :
      V.Slides (lastSlot a b (.id (b.tensor a)))
        (x ⊗ₜ[k] (y ⊗ₜ[k] w) :
          (V.word a).carrier ⊗[k] ((V.word b).carrier ⊗[k] (V.word a).carrier))
        ((x ⊗ₜ[k] y) ⊗ₜ[k] w :
          ((V.word a).carrier ⊗[k] (V.word b).carrier) ⊗[k] (V.word a).carrier) :=
    ((slides_id a x).tensor (slides_id (b.tensor a)
      (y ⊗ₜ[k] w : (V.word b).carrier ⊗[k] (V.word a).carrier))).comp (slides_assoc_inv x y w)
  have slide := (slides_id a (e i)).comp ((((slides_leftUnitor_inv (e i)).comp
    ((Slides.one c').tensor (slides_id a (e i)))).comp
      (slides_assoc (1 : (V.word a).carrier) (1 : (V.word b).carrier) (e i))).comp (last 1 1 (e i)))
  have same := (((((hc' i).tensor (g := .id a) (e i)).precomp
    (.word (.symInv (.leftUnitor a)))).comp (slides_assoc (e i) 1 (e i))
      (slides_assoc 1 (e' i) (e i))).comp (last (e i) 1 (e i)) (last 1 (e' i) (e i))).precomp
        (.id a)
  have mul : (((1 : (V.word a).carrier) ⊗ₜ[k] (1 : (V.word b).carrier)) ⊗ₜ[k] e i) *
      ((e i ⊗ₜ[k] (1 : (V.word b).carrier)) ⊗ₜ[k] (1 : (V.word a).carrier)) =
        (e i ⊗ₜ[k] (1 : (V.word b).carrier)) ⊗ₜ[k] e i := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  exact act_eq_right _ slide
    ((congrArg (fun r => (V.val _).str.rsmul (op r) (V.unitOf _)) mul).trans same)

variable (a b) in
/-- A cap on the first two of three points. -/
abbrev capOnFirst (c : BinarySentence G₁ (a.tensor b) .unit) :
    BinarySentence G₁ ((a.tensor b).tensor a) a :=
  (BinarySentence.word (.sym (.leftUnitor a))).comp (c.tensor (.id a))

variable (a b) in
/-- A cap on the last two of three points. -/
abbrev capOnLast (c : BinarySentence G₁ (b.tensor a) .unit) :
    BinarySentence G₁ ((a.tensor b).tensor a) a :=
  (BinarySentence.word (.symInv (.rightUnitor a))).comp <|
    ((BinarySentence.id a).tensor c).comp <| .word (.sym (.assoc a b a))

variable (a b) in
/-- A 1-morphism on the last two of three points, between the two rebracketings. -/
abbrev onLastTwo (h : BinarySentence G₁ (b.tensor a) (b.tensor a)) :
    BinarySentence G₁ ((a.tensor b).tensor a) ((a.tensor b).tensor a) :=
  (lastSlot a b h).comp (.word (.sym (.assoc a b a)))

/-- The cusp flip at a cap. -/
theorem cell_eq_of_flip_cap {c : BinarySentence G₁ (a.tensor b) .unit}
    {c' : BinarySentence G₁ (b.tensor a) .unit}
    {φ : Paragraph @G₂ ((BinarySentence.id a).comp ((capOnLast a b c').comp (l.tensor (.id a))))
      (z.comp ((capOnFirst a b c).comp (onLastTwo a b (.id (b.tensor a)))))}
    {ψ : Paragraph @G₂ (z.comp ((capOnLast a b c').comp
        ((BinarySentence.id (a.tensor b)).tensor (.id a))))
      ((BinarySentence.id a).comp ((capOnFirst a b c).comp (onLastTwo a b l')))}
    (hc' : V.LeftCyclic c') (hc : ∀ i, V.SameLeft c
      (e i ⊗ₜ[k] 1 : (V.word a).carrier ⊗[k] (V.word b).carrier)
      (1 ⊗ₜ[k] e' i : (V.word a).carrier ⊗[k] (V.word b).carrier))
    (hσ : Carries t σ (fun i => (e i ⊗ₜ[k] 1 : (V.word a).carrier ⊗[k] (V.word b).carrier))
      (fun i => (e i ⊗ₜ[k] 1 : (V.word a).carrier ⊗[k] (V.word b).carrier)))
    (hτ : Carries t τ (fun i => (e' i ⊗ₜ[k] e i : (V.word b).carrier ⊗[k] (V.word a).carrier))
      (fun _ => (1 : (V.word b).carrier ⊗[k] (V.word a).carrier)))
    (hζ : Keeps t ζ) (hζ' : Keeps t ζ') (hφ : Keeps t φ) (hψ : Keeps t ψ) :
    cell t ((Paragraph.whiskerRight ζ _).append <| φ.append <|
        .whiskerLeft _ (.whiskerLeft (capOnLast a b c') (σ.tensor (.idCell (.id a))))) =
      cell t ((Paragraph.whiskerLeft _ (.whiskerLeft (capOnFirst a b c) (.whiskerRight
          (.whiskerLeft _ (.tensor (.idCell (.id a)) τ)) _))).append <|
        ψ.append <| .whiskerRight ζ' _) := by
  refine cell_eq_of_leftCyclic
    ((leftCyclic_sym (.id _)).comp ((leftCyclic_rightUnitor_inv.comp
      (((leftCyclic_sym (.id _)).tensor hc').comp (leftCyclic_sym (.assoc _ _ _)))).comp
        ((leftCyclic_sym (.id _)).tensor (leftCyclic_sym (.id _))))) ?_
  have h₁ := (hζ.hcomp (keeps_sym (t := t) (.id _))).append_carries (hφ.append_carries
    (((hσ.tensor_id (.id a)).whiskerLeft fun i =>
      ((slides_assoc (e i) 1 1).comp ((slides_id a (e i)).tensor (Slides.one c'))).comp
        (slides_rightUnitor_inv (e i))).whiskerLeft fun i => slides_id a (e i)))
  have h₂ := (((((hτ.id_tensor (.id a)).whiskerLeft
    fun i => Slides.one (.word (.symInv (.assoc a b a)))).whiskerRight
      fun i => slides_assoc (1 : (V.word a).carrier) (e' i) (e i)).whiskerLeft
        fun i => Slides.one (capOnFirst a b c)).whiskerLeft
          fun i => Slides.one (.id a)).append_keeps (hψ.append (hζ'.hcomp (keeps_sym (.id _))))
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  refine Finset.sum_congr rfl fun i _ => ?_
  have last (x : (V.word a).carrier) (y : (V.word b).carrier) (w : (V.word a).carrier) :
      V.Slides (onLastTwo a b (.id (b.tensor a)))
        ((x ⊗ₜ[k] y) ⊗ₜ[k] w :
          ((V.word a).carrier ⊗[k] (V.word b).carrier) ⊗[k] (V.word a).carrier)
        ((x ⊗ₜ[k] y) ⊗ₜ[k] w :
          ((V.word a).carrier ⊗[k] (V.word b).carrier) ⊗[k] (V.word a).carrier) :=
    (slides_assoc x y w).comp (((slides_id a x).tensor (slides_id (b.tensor a)
      (y ⊗ₜ[k] w : (V.word b).carrier ⊗[k] (V.word a).carrier))).comp (slides_assoc_inv x y w))
  have slide := ((last 1 1 (e i)).comp (((Slides.one c).tensor (slides_id a (e i))).comp
    (slides_leftUnitor (e i)))).comp (slides_id a (e i))
  have same := ((((hc i).tensor (g := .id a) (e i)).postcomp (.word (.sym (.leftUnitor a)))).comp
    (last (e i) 1 (e i)) (last 1 (e' i) (e i))).postcomp (.id a)
  have mul : ((e i ⊗ₜ[k] (1 : (V.word b).carrier)) ⊗ₜ[k] (1 : (V.word a).carrier)) *
      (((1 : (V.word a).carrier) ⊗ₜ[k] (1 : (V.word b).carrier)) ⊗ₜ[k] e i) =
        (e i ⊗ₜ[k] (1 : (V.word b).carrier)) ⊗ₜ[k] e i := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  exact act_eq_left _ slide
    ((congrArg (fun r => (V.val _).str.lsmul r (V.unitOf _)) mul).trans same)

end Flips

end MarkedValues

end Morita.Alg2

end

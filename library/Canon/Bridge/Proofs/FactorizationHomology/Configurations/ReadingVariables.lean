/-
The cells of planes from the generators read in variables of their own.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.GeneratorCells

/-!
# From variables to the projections

Let the generators be, in variables of two and three planes, the tensor product, the unit and
their whiskerings, and let every projection depend on one variable. The projections are then the
variables themselves, up to isomorphism: a plane after the unit is that plane, and the middle of
three planes is seen through the product of the first two. So the generators have the cells of a
symmetric structure in the variables that the projections give.

## Main definitions

* `PlanesLaws.assocShift`, `PlanesLaws.leftShift`, `PlanesLaws.rightShift`,
  `PlanesLaws.braidShift`: the canonical isomorphisms between composites of generators.

## Main results

* `nonempty_planesCells_of_generatorCells`: the cells in the projections.
-/

universe u v u'

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

section Algebra

variable {E : Type*} [Category E] [MonoidalCategory E]

/-- Two squares give the square of their tensor product. -/
theorem tensor_square {a a' b b' c c' d d' : E} {f : a ⟶ c} {f' : a' ⟶ c'} {g : b ⟶ d}
    {g' : b' ⟶ d'} {p : a ⟶ b} {p' : a' ⟶ b'} {q : c ⟶ d} {q' : c' ⟶ d'} (h : f ≫ q = p ≫ g)
    (h' : f' ≫ q' = p' ≫ g') : (f ⊗ₘ f') ≫ (q ⊗ₘ q') = (p ⊗ₘ p') ≫ (g ⊗ₘ g') := by
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h, h']

theorem generator_assoc_aux {S S' T T' a b a' b' p₀ p₁ p₀' p₁' x y z x' y' z' : E} {c : S ⟶ T}
    {c' : S' ⟶ T'} {q : S ⟶ S'} {t : T ⟶ T'} {M : T ⟶ a ⊗ b} {M' : T' ⟶ a' ⊗ b'}
    {e₀ : p₀ ≅ a} {e₁ : p₁ ≅ b} {e₀' : p₀' ≅ a'} {e₁' : p₁' ≅ b'} {l₀ : a ⟶ x ⊗ y} {l₁ : b ⟶ z}
    {r₀ : a' ⟶ x} {r₁ : b' ⟶ y ⊗ z} {g : x ⟶ x'} {g' : y ⟶ y'} {g'' : z ⟶ z'}
    (hG : M ≫ (l₀ ⊗ₘ l₁) ≫ (α_ x y z).hom = t ≫ M' ≫ (r₀ ⊗ₘ r₁)) (hq : c ≫ t = q ≫ c') :
    (c ≫ (M ≫ (e₀.inv ⊗ₘ e₁.inv)) ≫
        ((e₀.hom ≫ l₀ ≫ (g ⊗ₘ g')) ⊗ₘ (e₁.hom ≫ l₁ ≫ g''))) ≫ (α_ x' y' z').hom =
      q ≫ c' ≫ (M' ≫ (e₀'.inv ⊗ₘ e₁'.inv)) ≫
        ((e₀'.hom ≫ r₀ ≫ g) ⊗ₘ (e₁'.hom ≫ r₁ ≫ (g' ⊗ₘ g''))) := by
  simp only [Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id_assoc]
  rw [← tensorHom_comp_tensorHom l₀ l₁ (g ⊗ₘ g') g'', ← tensorHom_comp_tensorHom r₀ r₁ g
    (g' ⊗ₘ g''), Category.assoc, associator_naturality, reassoc_of% hG, reassoc_of% hq]

theorem generator_unit_aux {S S' T a b p₀ p₁ x x' : E} {c : S ⟶ T} {q : S ⟶ S'} {t : T ⟶ x}
    {M : T ⟶ a ⊗ b} {e₀ : p₀ ≅ a} {e₁ : p₁ ≅ b} {l₀ : a ⟶ 𝟙_ E} {l₁ : b ⟶ x} {g : x ⟶ x'}
    {h : x' ⟶ S'} (hG : M ≫ (l₀ ⊗ₘ l₁) ≫ (λ_ x).hom = t) (hq : c ≫ t ≫ g ≫ h = q) :
    (c ≫ (M ≫ (e₀.inv ⊗ₘ e₁.inv)) ≫ ((e₀.hom ≫ l₀ ≫ 𝟙 _) ⊗ₘ (e₁.hom ≫ l₁ ≫ g))) ≫
        (λ_ x').hom ≫ h = q := by
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_assoc]
  rw [← tensorHom_comp_tensorHom l₀ l₁ (𝟙 _) g, Category.assoc, id_tensorHom,
    leftUnitor_naturality_assoc, reassoc_of% hG, hq]

theorem generator_unit_aux' {S S' T a b p₀ p₁ x x' : E} {c : S ⟶ T} {q : S ⟶ S'} {t : T ⟶ x}
    {M : T ⟶ a ⊗ b} {e₀ : p₀ ≅ a} {e₁ : p₁ ≅ b} {l₀ : a ⟶ x} {l₁ : b ⟶ 𝟙_ E} {g : x ⟶ x'}
    {h : x' ⟶ S'} (hG : M ≫ (l₀ ⊗ₘ l₁) ≫ (ρ_ x).hom = t) (hq : c ≫ t ≫ g ≫ h = q) :
    (c ≫ (M ≫ (e₀.inv ⊗ₘ e₁.inv)) ≫ ((e₀.hom ≫ l₀ ≫ g) ⊗ₘ (e₁.hom ≫ l₁ ≫ 𝟙 _))) ≫
        (ρ_ x').hom ≫ h = q := by
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_assoc]
  rw [← tensorHom_comp_tensorHom l₀ l₁ g (𝟙 _), Category.assoc, tensorHom_id,
    rightUnitor_naturality_assoc, reassoc_of% hG, hq]

theorem generator_braid_aux [BraidedCategory E] {S S' T' a b a' b' p₀' p₁' a₀ b₀ : E}
    {c' : S' ⟶ T'} {q : S ⟶ S'} {t : S ⟶ T'} {M : S ⟶ a ⊗ b} {M' : T' ⟶ a' ⊗ b'}
    {e₀' : p₀' ≅ a'} {e₁' : p₁' ≅ b'} {s₀ : a' ⟶ b} {s₁ : b' ⟶ a} {g₀ : a ⟶ a₀} {g₁ : b ⟶ b₀}
    (hG : M ≫ (β_ a b).hom = t ≫ M' ≫ (s₀ ⊗ₘ s₁)) (hq : t = q ≫ c') :
    (M ≫ (g₀ ⊗ₘ g₁)) ≫ (β_ a₀ b₀).hom =
      q ≫ c' ≫ (M' ≫ (e₀'.inv ⊗ₘ e₁'.inv)) ≫ ((e₀'.hom ≫ s₀ ≫ g₁) ⊗ₘ (e₁'.hom ≫ s₁ ≫ g₀)) := by
  simp only [Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id_assoc]
  rw [← tensorHom_comp_tensorHom s₀ s₁ g₁ g₀, BraidedCategory.braiding_naturality, reassoc_of% hG,
    hq, Category.assoc]

end Algebra

variable {hC : ContinuousComp (Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false))}
  {P : Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false) → Prop}
  {F : DiskFunctor.{v, u'} hC P} {hP : ∀ n, P (planes.{u} n)}

theorem index_toHom_comp_mulMap {l : ℕ} (f g : PlanesEmbedding l 2) (i : Fin l) :
    Fam.Hom.index (f.toHom.{u} ≫ mulMap.toHom) i = Fam.Hom.index (g.toHom ≫ mulMap.toHom) i := by
  rw [← PlanesEmbedding.toHom_comp, ← PlanesEmbedding.toHom_comp, index_toHom, index_toHom]
  exact congrArg some (Subsingleton.elim _ _)

theorem index_unitMap_comp_mulMap (f : PlanesEmbedding 1 2) (i : Fin 1) :
    Fam.Hom.index (f.toHom.{u} ≫ mulMap.toHom) i = Fam.Hom.index (𝟙 (planes.{u} 1)) i := by
  rw [← PlanesEmbedding.toHom_comp, ← PlanesEmbedding.toHom_refl, index_toHom, index_toHom]
  exact congrArg some (Subsingleton.elim _ _)

theorem index_mulMap_swapMap (i : Fin 2) :
    Fam.Hom.index mulMap.toHom.{u} i = Fam.Hom.index (swapMap.toHom.{u} ≫ mulMap.toHom) i := by
  rw [← PlanesEmbedding.toHom_comp, index_toHom, index_toHom]
  exact congrArg some (Subsingleton.elim _ _)

theorem index_projectHom_one (i : Fin 1) :
    Fam.Hom.index (projectHom.{u} (0 : Fin 1)) i = Fam.Hom.index (𝟙 (planes.{u} 1)) i := by
  rw [← PlanesEmbedding.toHom_refl, index_toHom, index_projectHom, Subsingleton.elim i 0]
  rfl

namespace PlanesLaws

variable (hF : PlanesLaws F hP)

/-- The canonical isomorphism between the two iterated multiplications. -/
def assocShift (z : F.obj (planesObj hP 3)) :
    (planesMap F hP mulMap.toHom).obj ((planesMap F hP mulLeftMap.toHom).obj z) ⟶
      (planesMap F hP mulMap.toHom).obj ((planesMap F hP mulRightMap.toHom).obj z) :=
  (planesComp mulLeftMap.toHom mulMap.toHom _ rfl).inv.app z ≫
    (hF.canon (mulLeftMap.toHom ≫ mulMap.toHom) (mulRightMap.toHom ≫ mulMap.toHom)
      (index_toHom_comp_mulMap _ _)).hom.app z ≫
    (planesComp mulRightMap.toHom mulMap.toHom _ rfl).hom.app z

/-- The canonical isomorphism from a plane multiplied by the unit on the left to the plane. -/
def leftShift (z : F.obj (planesObj hP 1)) :
    (planesMap F hP mulMap.toHom).obj ((planesMap F hP unitLeftMap.toHom).obj z) ⟶ z :=
  (planesComp unitLeftMap.toHom mulMap.toHom _ rfl).inv.app z ≫
    (hF.canon (unitLeftMap.toHom ≫ mulMap.toHom) (𝟙 _)
      (index_unitMap_comp_mulMap _)).hom.app z ≫ (F.mapId (planesObj hP 1)).hom.app z

/-- The canonical isomorphism from a plane multiplied by the unit on the right to the plane. -/
def rightShift (z : F.obj (planesObj hP 1)) :
    (planesMap F hP mulMap.toHom).obj ((planesMap F hP unitRightMap.toHom).obj z) ⟶ z :=
  (planesComp unitRightMap.toHom mulMap.toHom _ rfl).inv.app z ≫
    (hF.canon (unitRightMap.toHom ≫ mulMap.toHom) (𝟙 _)
      (index_unitMap_comp_mulMap _)).hom.app z ≫ (F.mapId (planesObj hP 1)).hom.app z

/-- The canonical isomorphism from the multiplication to the exchange followed by it. -/
def braidShift (z : F.obj (planesObj hP 2)) :
    (planesMap F hP mulMap.toHom).obj z ⟶
      (planesMap F hP mulMap.toHom).obj ((planesMap F hP swapMap.toHom).obj z) :=
  (hF.canon mulMap.toHom (swapMap.toHom ≫ mulMap.toHom) index_mulMap_swapMap).hom.app z ≫
    (planesComp swapMap.toHom mulMap.toHom _ rfl).hom.app z

end PlanesLaws

variable {E : Type u'} [Category.{v} E] [MonoidalCategory E]

/-- A member of a morphism, read through a morphism with the same indices. -/
def readMemberIso (hF : PlanesLaws F hP) (u : F.obj (planesObj hP 1) ⥤ E) {l : ℕ}
    (a : planes.{u} l ⟶ planes.{u} 2) (j : Fin 2) (χ : planes.{u} l ⟶ planes.{u} 1)
    (h : ∀ i, Fam.Hom.index (a ≫ projectHom j) i = Fam.Hom.index χ i) :
    readMember u a j ≅ planesMap F hP χ ⋙ u :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((planesComp a (projectHom j) _ rfl).symm ≪≫ hF.canon _ χ h) u

/-- The projections and the variables of planes. -/
structure ProjectionVariables (u : F.obj (planesObj hP 1) ⥤ E) {n : ℕ}
    (w : F.obj (planesObj hP n) ⥤ (Fin n → E)) where
  /-- A projection is a variable. -/
  iso : ∀ j, planesMap F hP (projectHom j) ⋙ u ≅ w ⋙ Pi.eval _ j

/-- The products of two variables. -/
def ProjectionVariables.pairIso {u : F.obj (planesObj hP 1) ⥤ E} {n : ℕ}
    {w : F.obj (planesObj hP n) ⥤ (Fin n → E)} (e : ProjectionVariables u w) (i j : Fin n) :
    w ⋙ evalTensor n i j ≅ planesCoords u n ⋙ evalTensor n i j :=
  NatIso.ofComponents (fun z => ((e.iso i).app z).symm ⊗ᵢ ((e.iso j).app z).symm) fun f =>
    tensor_square ((e.iso i).inv.naturality f) ((e.iso j).inv.naturality f)

variable [BraidedCategory E] (hF : PlanesLaws F hP) (u : F.obj (planesObj hP 1) ⥤ E)
  [u.IsEquivalence] {w₂ : F.obj (planesObj hP 2) ⥤ (Fin 2 → E)}
  {w₃ : F.obj (planesObj hP 3) ⥤ (Fin 3 → E)} [w₃.IsEquivalence]
  (G : GeneratorCells u w₂ w₃ (planesMap F hP unitMap.toHom) (planesMap F hP mulMap.toHom)
    (planesMap F hP mulLeftMap.toHom) (planesMap F hP mulRightMap.toHom)
    (planesMap F hP unitLeftMap.toHom) (planesMap F hP unitRightMap.toHom)
    (planesMap F hP swapMap.toHom) hF.assocShift hF.leftShift hF.rightShift hF.braidShift)

/-- One plane is its variable. -/
def oneProjection : planesMap F hP (projectHom (0 : Fin 1)) ⋙ u ≅ u :=
  Functor.isoWhiskerRight
    (hF.canon (projectHom 0) (𝟙 _) index_projectHom_one ≪≫ F.mapId (planesObj hP 1)) u

omit [w₃.IsEquivalence] in
include G hF in
theorem exists_projectionVariables₂
    (h : ∀ j, ∃ K : E ⥤ E,
      Nonempty (planesMap F hP (projectHom j) ⋙ u ≅ (w₂ ⋙ Pi.eval _ j) ⋙ K)) :
    Nonempty (ProjectionVariables u w₂) := by
  have key : ∀ (j : Fin 2) (a : PlanesEmbedding 1 2), a.index 0 = j →
      (planesMap F hP a.toHom ⋙ w₂ ⋙ Pi.eval _ j ≅ u) →
      Nonempty (planesMap F hP (projectHom j) ⋙ u ≅ w₂ ⋙ Pi.eval _ j) := fun j a ha g => by
    obtain ⟨K, ⟨eK⟩⟩ := h j
    have hi : ∀ i, Fam.Hom.index (a.toHom.{u} ≫ projectHom j) i =
        Fam.Hom.index (projectHom.{u} (0 : Fin 1)) i := fun i => by
      rw [index_comp_projectHom, index_toHom, index_projectHom, Subsingleton.elim i 0, ha]
      simp
    let η : u ⋙ K ≅ u ⋙ 𝟭 E :=
      Functor.isoWhiskerRight g.symm K ≪≫
        Functor.isoWhiskerLeft (planesMap F hP a.toHom) eK.symm ≪≫
        readMemberIso hF u a.toHom j (projectHom 0) hi ≪≫ oneProjection hF u ≪≫
        u.rightUnitor.symm
    exact ⟨eK ≪≫ Functor.isoWhiskerLeft _ (descendIso u η) ≪≫ Functor.rightUnitor _⟩
  exact ⟨⟨fun j => Nonempty.some (match j with
    | 0 => key 0 unitRightMap rfl G.unitRight₀
    | 1 => key 1 unitLeftMap rfl G.unitLeft₁)⟩⟩

omit [u.IsEquivalence] in
include G hF in
theorem exists_projectionVariables₃ (e₂ : ProjectionVariables u w₂)
    (h : ∃ K : E ⥤ E,
      Nonempty (planesMap F hP (projectHom (1 : Fin 3)) ⋙ u ≅ (w₃ ⋙ Pi.eval _ 1) ⋙ K)) :
    Nonempty (ProjectionVariables u w₃) := by
  obtain ⟨K, ⟨eK⟩⟩ := h
  have h0 : ∀ i, Fam.Hom.index (mulRightMap.toHom.{u} ≫ projectHom 0) i =
      Fam.Hom.index (projectHom.{u} (0 : Fin 3)) i := fun i => by
    rw [index_comp_projectHom, index_toHom, index_projectHom]
    fin_cases i <;> rfl
  have h2 : ∀ i, Fam.Hom.index (mulLeftMap.toHom.{u} ≫ projectHom 1) i =
      Fam.Hom.index (projectHom.{u} (2 : Fin 3)) i := fun i => by
    rw [index_comp_projectHom, index_toHom, index_projectHom]
    fin_cases i <;> rfl
  let e0 : planesMap F hP (projectHom (0 : Fin 3)) ⋙ u ≅ w₃ ⋙ Pi.eval _ 0 :=
    (readMemberIso hF u mulRightMap.toHom 0 _ h0).symm ≪≫
      Functor.isoWhiskerLeft _ (e₂.iso 0) ≪≫ G.right₀
  let e2 : planesMap F hP (projectHom (2 : Fin 3)) ⋙ u ≅ w₃ ⋙ Pi.eval _ 2 :=
    (readMemberIso hF u mulLeftMap.toHom 1 _ h2).symm ≪≫
      Functor.isoWhiskerLeft _ (e₂.iso 1) ≪≫ G.left₁
  -- the morphism that keeps the first two planes
  let a : planes.{u} 3 ⟶ planes.{u} 2 := keepHom Fin.castSucc
  have ha : ∀ i, Fam.Hom.index a i = ![some 0, some 1, none] i := fun i => by
    fin_cases i
    · exact (index_keepHom (ι := Fin.castSucc) (Fin.castSucc_injective 2) (0 : Fin 2)).1
    · exact (index_keepHom (ι := Fin.castSucc) (Fin.castSucc_injective 2) (1 : Fin 2)).1
    · exact (index_keepHom_of_notMem (ι := Fin.castSucc) (i := Fin.last 2)
        fun j => Fin.castSucc_ne_last j).1
  have ha0 : ∀ i, Fam.Hom.index (a ≫ projectHom 0) i =
      Fam.Hom.index (projectHom.{u} (0 : Fin 3)) i := fun i => by
    rw [index_comp_projectHom, ha, index_projectHom]
    fin_cases i <;> rfl
  have ha1 : ∀ i, Fam.Hom.index (a ≫ projectHom 1) i =
      Fam.Hom.index (projectHom.{u} (1 : Fin 3)) i := fun i => by
    rw [index_comp_projectHom, ha, index_projectHom]
    fin_cases i <;> rfl
  have hl : ∀ i, Fam.Hom.index (mulLeftMap.toHom.{u} ≫ projectHom 0) i =
      Fam.Hom.index (a ≫ mulMap.toHom) i := fun i => by
    rw [index_comp_projectHom, index_toHom, Fam.Hom.index_comp, ha]
    fin_cases i <;> rfl
  let θ : w₃ ⋙ evalTensor 3 0 1 ≅
      w₃ ⋙ Functor.prod' (Pi.eval _ 0) (Pi.eval _ 1 ⋙ K) ⋙ tensor E :=
    G.left₀.symm ≪≫ Functor.isoWhiskerLeft _ (e₂.iso 0).symm ≪≫
      readMemberIso hF u mulLeftMap.toHom 0 _ hl ≪≫
      Functor.isoWhiskerRight (planesComp a mulMap.toHom _ rfl) u ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ G.mulIso ≪≫
      NatIso.ofComponents
        (fun z => (((e₂.iso 0).app _).symm ≪≫ (readMemberIso hF u a 0 _ ha0).app z ≪≫ e0.app z) ⊗ᵢ
          (((e₂.iso 1).app _).symm ≪≫ (readMemberIso hF u a 1 _ ha1).app z ≪≫ eK.app z))
        (fun f => tensor_square
          (((Functor.isoWhiskerLeft _ (e₂.iso 0)).symm ≪≫ readMemberIso hF u a 0 _ ha0 ≪≫
            e0).hom.naturality f)
          (((Functor.isoWhiskerLeft _ (e₂.iso 1)).symm ≪≫ readMemberIso hF u a 1 _ ha1 ≪≫
            eK).hom.naturality f))
  let ins : E ⥤ (Fin 3 → E) := Functor.pi' fun
    | 0 => (Functor.const E).obj (𝟙_ E)
    | 1 => 𝟭 E
    | 2 => (Functor.const E).obj (𝟙_ E)
  let κ : 𝟭 E ≅ K :=
    (NatIso.ofComponents (fun x => (λ_ x).symm) fun {x y} f => by
        exact (leftUnitor_inv_naturality f).trans (congrArg (_ ≫ ·) (id_tensorHom _ _).symm) :
      𝟭 E ≅ ins ⋙ evalTensor 3 0 1) ≪≫
      Functor.isoWhiskerLeft ins (descendIso w₃ θ) ≪≫
      (NatIso.ofComponents (fun x => λ_ (K.obj x)) fun {x y} f => by
        exact (congrArg (· ≫ _) (id_tensorHom _ _)).trans (leftUnitor_naturality (K.map f)) :
      ins ⋙ Functor.prod' (Pi.eval _ 0) (Pi.eval _ 1 ⋙ K) ⋙ tensor E ≅ K)
  let e1 : planesMap F hP (projectHom (1 : Fin 3)) ⋙ u ≅ w₃ ⋙ Pi.eval _ 1 :=
    eK ≪≫ Functor.isoWhiskerLeft _ κ.symm ≪≫ Functor.rightUnitor _
  exact ⟨⟨fun | 0 => e0 | 1 => e1 | 2 => e2⟩⟩

include G in
/-- **The generators have the cells of the tensor product in the projections.** -/
theorem nonempty_planesCells_of_generatorCells
    (h₂ : ∀ j, ∃ K : E ⥤ E,
      Nonempty (planesMap F hP (projectHom j) ⋙ u ≅ (w₂ ⋙ Pi.eval _ j) ⋙ K))
    (h₃ : ∃ K : E ⥤ E,
      Nonempty (planesMap F hP (projectHom (1 : Fin 3)) ⋙ u ≅ (w₃ ⋙ Pi.eval _ 1) ⋙ K)) :
    Nonempty (PlanesCells hF u) := by
  obtain ⟨e⟩ := exists_projectionVariables₂ hF u G h₂
  obtain ⟨f⟩ := exists_projectionVariables₃ hF u G e h₃
  let one : u ≅ planesCoords u 1 ⋙ Pi.eval _ 0 :=
    NatIso.ofComponents (fun z => ((oneProjection hF u).app z).symm)
      (fun g => (oneProjection hF u).inv.naturality g)
  have hone : ∀ (a : planes.{u} 1 ⟶ planes.{u} 1) (h) (h') (z : F.obj (planesObj hP 1)),
      u.map ((hF.canon a (𝟙 _) h).hom.app z) ≫ u.map ((F.mapId (planesObj hP 1)).hom.app z) ≫
        one.hom.app z ≫ 𝟙 _ = u.map ((hF.canon a (projectHom 0) h').hom.app z) := fun a h h' z => by
    have hh : u.map ((hF.canon a (projectHom 0) h').hom.app z) ≫ (oneProjection hF u).hom.app z =
        u.map ((hF.canon a (𝟙 _) h).hom.app z) ≫
          u.map ((F.mapId (planesObj hP 1)).hom.app z) := by
      refine (u.map_comp _ _).symm.trans (Eq.trans (congrArg u.map ?_) (u.map_comp _ _))
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (congrArg (fun t => t.app z) (hF.canon_trans a (projectHom 0) (𝟙 _) h'
          index_projectHom_one h)))
    rw [Category.comp_id, ← Category.assoc, ← hh, Category.assoc]
    exact (congrArg (_ ≫ ·) ((oneProjection hF u).hom_inv_id_app z)).trans (Category.comp_id _)
  refine ⟨{
    mul := G.mulIso ≪≫ e.pairIso 0 1
    unit := G.unitIso
    left₀ := Functor.isoWhiskerLeft _ (e.iso 0) ≪≫ G.left₀ ≪≫ f.pairIso 0 1
    left₁ := Functor.isoWhiskerLeft _ (e.iso 1) ≪≫ G.left₁ ≪≫
      NatIso.ofComponents (fun z => ((f.iso 2).app z).symm) (fun g => (f.iso 2).inv.naturality g)
    right₀ := Functor.isoWhiskerLeft _ (e.iso 0) ≪≫ G.right₀ ≪≫
      NatIso.ofComponents (fun z => ((f.iso 0).app z).symm) (fun g => (f.iso 0).inv.naturality g)
    right₁ := Functor.isoWhiskerLeft _ (e.iso 1) ≪≫ G.right₁ ≪≫ f.pairIso 1 2
    unitLeft₀ := Functor.isoWhiskerLeft _ (e.iso 0) ≪≫ G.unitLeft₀ ≪≫
      NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
    unitLeft₁ := Functor.isoWhiskerLeft _ (e.iso 1) ≪≫ G.unitLeft₁ ≪≫ one
    unitRight₀ := Functor.isoWhiskerLeft _ (e.iso 0) ≪≫ G.unitRight₀ ≪≫ one
    unitRight₁ := Functor.isoWhiskerLeft _ (e.iso 1) ≪≫ G.unitRight₁ ≪≫
      NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
    swap₀ := Functor.isoWhiskerLeft _ (e.iso 0) ≪≫ G.swap₀ ≪≫
      NatIso.ofComponents (fun z => ((e.iso 1).app z).symm) (fun g => (e.iso 1).inv.naturality g)
    swap₁ := Functor.isoWhiskerLeft _ (e.iso 1) ≪≫ G.swap₁ ≪≫
      NatIso.ofComponents (fun z => ((e.iso 0).app z).symm) (fun g => (e.iso 0).inv.naturality g)
    assoc := fun z h => generator_assoc_aux (e₀ := (e.iso 0).app _) (e₁ := (e.iso 1).app _)
      (e₀' := (e.iso 0).app _) (e₁' := (e.iso 1).app _) (G.assoc z) ?_
    unit_left := fun z h => ?_
    unit_right := fun z h => ?_
    braid := fun z h => generator_braid_aux (e₀' := (e.iso 0).app _) (e₁' := (e.iso 1).app _)
      (G.braid z) (u.map_comp _ _) }⟩
  · refine (u.map_comp _ _).symm.trans ((congrArg u.map ?_).trans (u.map_comp _ _))
    exact Iso.hom_inv_id_app_assoc _ z _
  · refine (congrArg (_ ≫ ·) (Category.comp_id _).symm).trans (generator_unit_aux
      (e₀ := (e.iso 0).app _) (e₁ := (e.iso 1).app _) (G.unit_left z) ?_)
    rw [PlanesLaws.leftShift, u.map_comp, u.map_comp, Category.assoc, Category.assoc,
      ← u.map_comp_assoc, Iso.hom_inv_id_app, u.map_id, Category.id_comp]
    exact hone _ _ _ z
  · refine (congrArg (_ ≫ ·) (Category.comp_id _).symm).trans (generator_unit_aux'
      (e₀ := (e.iso 0).app _) (e₁ := (e.iso 1).app _) (G.unit_right z) ?_)
    rw [PlanesLaws.rightShift, u.map_comp, u.map_comp, Category.assoc, Category.assoc,
      ← u.map_comp_assoc, Iso.hom_inv_id_app, u.map_id, Category.id_comp]
    exact hone _ _ _ z

end FactorizationHomology.Bridge

end

import Canon.ClassicalLanglands.Picard.TensorMap.Sanity
import Canon.Lemmas.CategoryTheory.Bicategory.StrongTransPrecomp
import Canon.Lemmas.ClassicalLanglands.Picard.RigidifiedKernel
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.Transformation
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.OfPseudofunctorMap

/-!
# Inverse images between Picard stacks, on automorphisms

An invertible function `c` is an automorphism of each line bundle.  It is the identity only for
`c = 1`, and the inverse image along a morphism `σ` takes it to the inverse image of `c`.  So a
morphism that takes `c` to one also takes this automorphism to the identity.
-/

noncomputable section

universe u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry TopologicalSpace
open AlgebraicGeometry.LineBundleTensor ClassicalLanglands.PicardMapsTests
open FurtherTheory.PicardTensorSanity
open ClassicalLanglands.PicardPrestackTests (baseChange)
open scoped CategoryTheory.Bicategory

namespace ClassicalLanglands.PicardTensorMapTests

section

variable {D : Type u₁} [Category.{v₁} D] {F G : LocallyDiscrete D ⥤ᵖ Cat.{v₂, u₂}} {R : D}

/-- A transformation on a morphism in a fibre. -/
theorem map_overId (α : Pseudofunctor.StrongTrans F G) {x y : F.obj ⟨R⟩} (g : x ⟶ y) :
    (Pseudofunctor.Grothendieck.map α).map (overId g) =
      overId ((α.app ⟨R⟩).toFunctor.map g) := by
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ((Category.id_comp _).trans ?_)
  have h := (Pseudofunctor.Grothendieck.Hom.congr ((Pseudofunctor.Grothendieck.map α).map_id
    (⟨R, x⟩ : Pseudofunctor.Grothendieck F))).trans (Category.id_comp _)
  exact (congrArg ((α.naturality (𝟙 R).toLoc).inv.toNatTrans.app x ≫ ·)
    ((α.app ⟨R⟩).toFunctor.map_comp _ g)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (α.app ⟨R⟩).toFunctor.map g) h))

/-- A morphism in a fibre is the identity if it is so over the base. -/
theorem eq_id_of_overId {x : F.obj ⟨R⟩} {g : x ⟶ x}
    (h : overId g = 𝟙 (⟨R, x⟩ : Pseudofunctor.Grothendieck F)) : g = 𝟙 x := by
  have h' := (Pseudofunctor.Grothendieck.Hom.congr h).trans (Category.id_comp _)
  exact (((Cat.Hom.toNatIso (F.mapId ⟨R⟩)).app x).cancel_iso_hom_left _ _).1
    (h'.trans (Category.comp_id _).symm)

end

/-- A function that acts on a line bundle as the identity is one. -/
theorem eq_one_of_scale_eq_id {Y : Scheme.{u}} {M : Y.Modules} (hM : M.IsInvertible)
    {c : Γ(Y, ⊤)} (h : Scheme.Modules.scale M c = 𝟙 M) : c = 1 := by
  choose U hU e he using hM.exists_isGenerator
  refine Y.sheaf.eq_of_locally_eq' U ⊤ (fun p => homOfLE le_top)
    (fun p _ => Opens.mem_iSup.2 ⟨p, hU p⟩) _ _ fun p => (he p (U p) le_rfl).1 ?_
  have h' := congrArg (fun φ : M ⟶ M => φ.app (U p) (M.res le_rfl (e p))) h
  simp only [Scheme.Modules.scale_app] at h'
  refine Eq.trans h' ?_
  refine Eq.trans (one_smul _ _).symm (congrArg (· • M.res le_rfl (e p)) ?_)
  exact (map_one (Y.presheaf.map (homOfLE (le_top : U p ≤ ⊤)).op).hom).symm

section

variable {𝒮 : Type*} [Category* 𝒮] {C D : BasedCategory 𝒮} {m m' : C ⥤ᵇ D} {P : C.obj}

/-- The value of a functor at an endomorphism, with another name for its source. -/
theorem map_eq_id_iff_of_heq {μ : P ⟶ P} {a : D.obj} (ha : m.obj P = a) {f : a ⟶ a}
    (hf : m.map μ ≍ f) : m.map μ = 𝟙 _ ↔ f = 𝟙 _ := by
  subst ha
  rw [eq_of_heq hf]

/-- The value of a composite at an endomorphism, with another name for the source of its first
value. -/
theorem comp_map_eq_id {B : BasedCategory 𝒮} (E : D ⥤ᵇ B) {μ : P ⟶ P} {a : D.obj}
    (ha : m.obj P = a) {f : a ⟶ a} (hf : m.map μ ≍ f) (hE : E.map f = 𝟙 _) :
    (m.comp E).map μ = 𝟙 _ := by
  subst ha
  obtain rfl := eq_of_heq hf
  exact hE

/-- Isomorphic functors take the same endomorphisms to the identity. -/
theorem map_eq_id_iff_of_iso (i : m ≅ m') (μ : P ⟶ P) : m.map μ = 𝟙 _ ↔ m'.map μ = 𝟙 _ := by
  have key {m m' : C ⥤ᵇ D} (i : m ≅ m') (h : m.map μ = 𝟙 _) : m'.map μ = 𝟙 _ := by
    have h₁ : m.map μ ≫ i.hom.app P = i.hom.app P ≫ m'.map μ := i.hom.naturality μ
    have h₂ : i.inv.app P ≫ i.hom.app P = 𝟙 _ := congrArg (fun t : m' ⟶ m' => t.app P) i.inv_hom_id
    rw [h, Category.id_comp] at h₁
    rw [← Category.id_comp (m'.map μ), ← h₂, Category.assoc, ← h₁]
  exact ⟨key i, key i.symm⟩

end

/-- A transformation on an endomorphism, as a morphism of prestacks. -/
theorem map_eq_id_of_eq {k : Type u} [CommRing k]
    {Φ Ψ : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1}} {hΦ : ∀ R, IsGroupoid (Φ.obj R)}
    {hΨ : ∀ R, IsGroupoid (Ψ.obj R)} (α : Pseudofunctor.StrongTrans Φ Ψ)
    {E : (ClassicalPrestack.ofPseudofunctor Φ hΦ).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.ofPseudofunctor Ψ hΨ).toBasedCategory}
    (hE : E = ClassicalPrestack.ofPseudofunctorMap α) {R : CommAlgCat.{u} k} {x : Φ.obj ⟨R⟩}
    (g : x ⟶ x) (h : (α.app ⟨R⟩).toFunctor.map g = 𝟙 _) : E.map (overId g) = 𝟙 _ := by
  subst hE
  have h' : (Pseudofunctor.Grothendieck.map α).map (overId g) = 𝟙 _ := by
    rw [map_overId, h]
    exact overId_id _
  exact h'

section

variable {C : Type (u + 1)} [Category.{u} C] {k : Type u} [CommRing k] {F F' : C ⥤ Scheme.{u}}
  (H : CommAlgCat.{u} k ⥤ Cᵒᵖ) (τ : F' ⟶ F) {R : CommAlgCat.{u} k}

/-- Only the function one acts on a line bundle as the identity. -/
theorem overId_scale_eq_id_iff (x : (points F H).obj ⟨R⟩) (c : (Γ(F.obj (H.obj R).unop, ⊤))ˣ) :
    overId (scale c x) = 𝟙 (⟨R, x⟩ : Pseudofunctor.Grothendieck (points F H)) ↔ c = 1 := by
  refine ⟨fun h => Units.ext (eq_one_of_scale_eq_id x.of.property
    (congrArg moduleHom (eq_id_of_overId h))), ?_⟩
  rintro rfl
  refine (congrArg overId ?_).trans (overId_id x)
  exact Core.hom_ext (ObjectProperty.hom_ext _ (Scheme.Modules.scale_one _))

/-- In the tensor product of line bundles the automorphism `(c, d)` of a pair becomes the identity
only for `c * d = 1`. -/
theorem tensorOfPairs_map_scale_eq_id_iff (hΦ : ∀ R, IsGroupoid ((points F H).obj R))
    (c d : (Γ(F.obj (H.obj R).unop, ⊤))ˣ) (x y : (points F H).obj ⟨R⟩) :
    (FurtherTheory.tensorOfPairs F H hΦ).map (pairMap hΦ (scale c x) (scale d y)) = 𝟙 _ ↔
      c * d = 1 :=
  let z : (points F H).obj ⟨R⟩ :=
    tensorFiber x (FurtherTheory.PairProduct.moved (pair hΦ x y)).fiber
  (map_eq_id_iff_of_heq (a := (⟨R, z⟩ : Pseudofunctor.Grothendieck (points F H))) rfl
    (heq_of_eq (tensorOfPairs_map_scale hΦ c d x y))).trans (overId_scale_eq_id_iff H z (c * d))

/-- The inverse image along a natural transformation, on line bundles. -/
def pullbackTrans : Pseudofunctor.StrongTrans (points F H) (points F' H) :=
  Pseudofunctor.StrongTrans.compLeft H.toPseudofunctor (lineBundleStackPullback τ)

/-- The inverse image along a natural transformation, as a morphism of prestacks of line bundles. -/
def pullbackPoints (h : ∀ R, IsGroupoid ((points F H).obj R))
    (h' : ∀ R, IsGroupoid ((points F' H).obj R)) :
    (ClassicalPrestack.ofPseudofunctor (points F H) h).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.ofPseudofunctor (points F' H) h').toBasedCategory :=
  ClassicalPrestack.ofPseudofunctorMap (pullbackTrans H τ)

theorem pullbackTrans_map_scale (z : (points F H).obj ⟨R⟩) (c : (Γ(F.obj (H.obj R).unop, ⊤))ˣ)
    (hc : (τ.app (H.obj R).unop).appTop c.1 = 1) :
    ((pullbackTrans H τ).app ⟨R⟩).toFunctor.map (scale c z) = 𝟙 _ := by
  refine Core.hom_ext (ObjectProperty.hom_ext _ ?_)
  refine (FurtherNotions.RigidifiedPicard.pullback_map_scale _ z.of.obj c.1).trans ?_
  exact (congrArg (Scheme.Modules.scale _) hc).trans (Scheme.Modules.scale_one _)

/-- A function whose inverse image is one acts trivially after inverse image. -/
theorem pullbackPoints_map_scale {h : ∀ R, IsGroupoid ((points F H).obj R)}
    {h' : ∀ R, IsGroupoid ((points F' H).obj R)} (z : (points F H).obj ⟨R⟩)
    (c : (Γ(F.obj (H.obj R).unop, ⊤))ˣ) (hc : (τ.app (H.obj R).unop).appTop c.1 = 1) :
    (pullbackPoints H τ h h').map (overId (scale c z)) = 𝟙 _ := by
  have h := map_eq_id_of_eq (pullbackTrans H τ) (E := pullbackPoints H τ h h') rfl _
    (pullbackTrans_map_scale H τ z c hc)
  exact h

/-- The automorphism `(c, 1)` of a pair becomes the identity in the inverse image of the tensor
product if the inverse image of `c` is one. -/
theorem tensorOfPairs_comp_map_scale {F : C ⥤ Scheme.{u}} (τ : F ⟶ F)
    (hΦ : ∀ R, IsGroupoid ((points F H).obj R)) (c : (Γ(F.obj (H.obj R).unop, ⊤))ˣ)
    (hc : (τ.app (H.obj R).unop).appTop c.1 = 1) (x y : (points F H).obj ⟨R⟩) :
    ((FurtherTheory.tensorOfPairs F H hΦ).comp (pullbackPoints H τ hΦ hΦ)).map
      (pairMap hΦ (scale c x) (scale 1 y)) = 𝟙 _ := by
  let z : (points F H).obj ⟨R⟩ :=
    tensorFiber x (FurtherTheory.PairProduct.moved (pair hΦ x y)).fiber
  have h := pullbackPoints_map_scale H τ (h := hΦ) (h' := hΦ) z (c * 1)
    (by rw [mul_one]; exact hc)
  exact comp_map_eq_id (pullbackPoints H τ hΦ hΦ)
    (a := (⟨R, z⟩ : Pseudofunctor.Grothendieck (points F H))) rfl
    (heq_of_eq (tensorOfPairs_map_scale hΦ c 1 x y)) h

/-- The automorphism `(c, d)` of a pair in a morphism isomorphic to the tensor product, with other
names for all that is involved. -/
theorem map_eq_id_iff_of_iso_tensorOfPairs (hΦ : ∀ R, IsGroupoid ((points F H).obj R))
    {Z Q : ClassicalPrestack k} (hZ : Z = ClassicalPrestack.ofPseudofunctor (points F H) hΦ)
    (hQ : Q = Z.prod Z) {m m₀ : Q.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    (hm : m₀ ≍ FurtherTheory.tensorOfPairs F H hΦ) (i : Nonempty (m ≅ m₀))
    (c d : (Γ(F.obj (H.obj R).unop, ⊤))ˣ) (x y : (points F H).obj ⟨R⟩) {P : Q.obj}
    (hP : P ≍ pair hΦ x y) {μ : P ⟶ P} (hμ : μ ≍ pairMap hΦ (scale c x) (scale d y)) :
    m.map μ = 𝟙 _ ↔ c * d = 1 := by
  subst hZ hQ
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hμ
  obtain ⟨i⟩ := i
  exact (map_eq_id_iff_of_iso i _).trans (tensorOfPairs_map_scale_eq_id_iff H hΦ c d x y)

/-- The automorphism `(c, 1)` of a pair in the inverse image of the tensor product, with other names
for all that is involved. -/
theorem comp_map_eq_id_of_tensorOfPairs {F : C ⥤ Scheme.{u}} (τ : F ⟶ F)
    (hΦ : ∀ R, IsGroupoid ((points F H).obj R)) {Z Q : ClassicalPrestack k}
    (hZ : Z = ClassicalPrestack.ofPseudofunctor (points F H) hΦ) (hQ : Q = Z.prod Z)
    {m : Q.toBasedCategory ⥤ᵇ Z.toBasedCategory} (hm : m ≍ FurtherTheory.tensorOfPairs F H hΦ)
    {E : Z.toBasedCategory ⥤ᵇ Z.toBasedCategory} (hE : E ≍ pullbackPoints H τ hΦ hΦ)
    (c : (Γ(F.obj (H.obj R).unop, ⊤))ˣ) (hc : (τ.app (H.obj R).unop).appTop c.1 = 1)
    (x y : (points F H).obj ⟨R⟩) {P : Q.obj} (hP : P ≍ pair hΦ x y) {μ : P ⟶ P}
    (hμ : μ ≍ pairMap hΦ (scale c x) (scale 1 y)) : (m.comp E).map μ = 𝟙 _ := by
  subst hZ hQ
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hE
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hμ
  exact tensorOfPairs_comp_map_scale H τ hΦ c hc x y

end

variable {k : CommRingCat.{u}} {X Y : Over (Spec k)} {R : CommAlgCat.{u} k}

/-- The inverse image along `σ`, as a morphism of Picard stacks. -/
def pullbackMap (σ : Y ⟶ X) :
    (picardPrestack X).toBasedCategory ⥤ᵇ (picardPrestack Y).toBasedCategory :=
  pullbackPoints (F := tensorLeft X ⋙ Over.forget (Spec k))
    (F' := tensorLeft Y ⋙ Over.forget (Spec k)) (algSpec k).rightOp
    (Functor.whiskerRight ((curriedTensor _).map σ) (Over.forget _)) (isGroupoid_picardPoints X)
    (isGroupoid_picardPoints Y)

/-- The automorphism `(c, d)` of a pair of line bundles, for invertible functions `c` and `d`. -/
def pairScale (L M : (baseChange X R).LineBundle) (c d : (Γ(baseChange X R, ⊤))ˣ) :
    pairOf X R L M ⟶ pairOf X R L M :=
  pairMap (isGroupoid_picardPoints X)
    (scale (F := tensorLeft X ⋙ Over.forget (Spec k)) (H := (algSpec k).rightOp) c ⟨L⟩)
    (scale (F := tensorLeft X ⋙ Over.forget (Spec k)) (H := (algSpec k).rightOp) d ⟨M⟩)

/-- In a morphism isomorphic to the tensor product the automorphism `(c, d)` of a pair becomes the
identity only if `c * d = 1`. -/
theorem map_pairScale_eq_id_iff
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : Nonempty (m ≅ FurtherTheory.picardTensor X)) (L M : (baseChange X R).LineBundle)
    (c d : (Γ(baseChange X R, ⊤))ˣ) : m.map (pairScale L M c d) = 𝟙 _ ↔ c * d = 1 :=
  map_eq_id_iff_of_iso_tensorOfPairs (F := tensorLeft X ⋙ Over.forget (Spec k))
    (algSpec k).rightOp (isGroupoid_picardPoints X) (Z := picardPrestack X) (Q := picardSquare X)
    rfl rfl (m := m) (m₀ := FurtherTheory.picardTensor X) HEq.rfl hm c d ⟨L⟩ ⟨M⟩
    (P := pairOf X R L M) HEq.rfl (μ := pairScale L M c d) HEq.rfl

/-- In the inverse image of the tensor product along `σ` the automorphism `(c, 1)` of a pair becomes
the identity if the inverse image of `c` is one. -/
theorem map_pairScale_eq_id {σ : X ⟶ X}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : m = (FurtherTheory.picardTensor X).comp (pullbackMap σ))
    (L M : (baseChange X R).LineBundle) (c : (Γ(baseChange X R, ⊤))ˣ)
    (hc : (σ ▷ (algSpec k).obj (op R)).left.appTop c.1 = 1) :
    m.map (pairScale L M c 1) = 𝟙 _ := by
  subst hm
  exact comp_map_eq_id_of_tensorOfPairs (F := tensorLeft X ⋙ Over.forget (Spec k))
    (algSpec k).rightOp (Functor.whiskerRight ((curriedTensor _).map σ) (Over.forget _))
    (isGroupoid_picardPoints X) (Z := picardPrestack X) (Q := picardSquare X) rfl rfl
    (m := FurtherTheory.picardTensor X) HEq.rfl (E := pullbackMap σ) HEq.rfl c hc ⟨L⟩ ⟨M⟩
    (P := pairOf X R L M) HEq.rfl (μ := pairScale L M c 1) HEq.rfl

end ClassicalLanglands.PicardTensorMapTests

end

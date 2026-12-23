import Canon.Lemmas.CategoryTheory.FiberedCategory.Restriction
import Canon.Lemmas.CategoryTheory.FiberedCategory.StackDescent
import Canon.Lemmas.CategoryTheory.FiberedCategory.TotalCategory
import Canon.Lemmas.FurtherProofs.BasicBundle.SchematicDescent

/-!
# Base change of stacks

Let `p` be a category over the objects over `B`, for example a stack in groupoids. Its base change
to an object `Z` over `B` consists of the objects with a map from their base to `Z`. The base change
of a stack is a stack, and the base change of an algebraic stack is algebraic.

## Main definitions

* `CategoryTheory.Functor.baseProjection p Z`: the base change of `p` to `Z`, with its projection to
  the objects over `Z`.

## Main results

* `CategoryTheory.Functor.IsStackInGroupoids.baseProjection`: base change of stacks.
* `CategoryTheory.Functor.IsSchematicAt.baseProjection`: base change of representable morphisms.
* `CategoryTheory.Functor.isSchematicAt_baseProjection_iff`: morphisms to the base change are tested
  on an atlas of the stack.
* `CategoryTheory.Functor.IsSchematicAt.map`: isomorphisms of `Z`.
-/

noncomputable section

universe w v w' v' u

open CategoryTheory Limits AlgebraicGeometry

namespace CategoryTheory.Functor

section General

variable {C : Type w'} [Category.{v'} C] {B : C} {𝒳 : Type w} [Category.{v} 𝒳]

/-- The **base change** of a category over `B` to an object `Z` over `B`, with its projection to the
objects over `Z`: an object of the base change is an object with a map from its base to `Z`. -/
abbrev baseProjection (p : 𝒳 ⥤ Over B) (Z : Over B) : CostructuredArrow p Z ⥤ Over Z.left :=
  CostructuredArrow.toOver p Z ⋙ Z.iteratedSliceForward

variable {p : 𝒳 ⥤ Over B} {Z : Over B}

/-- Maps to the base of an object of the base change, over `Z`, are maps to its base over `B`. -/
theorem baseProjection_induction (a : CostructuredArrow p Z)
    {motive : ∀ R : Over Z.left, (R ⟶ (baseProjection p Z).obj a) → Prop}
    (h : ∀ (R : Over B) (f : R ⟶ p.obj a.left),
      motive (Over.mk (f.left ≫ a.hom.left)) (Over.homMk f.left)) (R : Over Z.left)
    (f : R ⟶ (baseProjection p Z).obj a) : motive R f := by
  obtain ⟨S, r, rfl⟩ := R.mk_surjective
  have key : ∀ (g : S ⟶ (p.obj a.left).left) (hg : g ≫ a.hom.left = r),
      motive (Over.mk r) (Over.homMk g hg) := by
    rintro g rfl
    exact h (Over.mk (g ≫ (p.obj a.left).hom)) (Over.homMk g)
  exact key f.left (Over.w f)

/-- The map of bases over `B` of a map of bases over `Z`. -/
def baseProjectionHom {a b : CostructuredArrow p Z}
    (g : (baseProjection p Z).obj a ⟶ (baseProjection p Z).obj b) : p.obj a.left ⟶ p.obj b.left :=
  Over.homMk g.left (by
    rw [← Over.w a.hom, ← Over.w b.hom]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Z.hom) (Over.w g)))

/-- The map of bases over `B` of a map of bases over `Z` is compatible with the maps to `Z`. -/
theorem baseProjectionHom_comp_hom {a b : CostructuredArrow p Z}
    (g : (baseProjection p Z).obj a ⟶ (baseProjection p Z).obj b) :
    baseProjectionHom g ≫ b.hom = a.hom :=
  Over.OverMorphism.ext (Over.w g)

/-- The base change of a category fibred in groupoids is fibred in groupoids. -/
instance [p.IsFiberedInGroupoids] : (baseProjection p Z).IsFiberedInGroupoids where
  exists_lift {a R} f := by
    induction R, f using baseProjection_induction a with
    | h R f =>
      obtain ⟨b, φ, rfl, hφ⟩ := IsFiberedInGroupoids.exists_restrict p a.left f
      obtain rfl : p.map φ = f := by simpa using hφ
      let ψ : CostructuredArrow.mk (p.map φ ≫ a.hom) ⟶ a := CostructuredArrow.homMk φ
      exact ⟨_, ψ, IsHomLift.map ψ⟩
  isStronglyCartesian {a b} φ :=
    { toIsHomLift := .map φ
      universal_property' := fun {a'} g f' _ ↦ by
        have hf : g ≫ (baseProjection p Z).map φ = (baseProjection p Z).map f' :=
          IsHomLift.eq_of_isHomLift _ _ f'
        obtain ⟨χ, ⟨hχ, hχ'⟩, hu⟩ := IsFiberedInGroupoids.existsUnique_lift (p := p) φ.left f'.left
          (baseProjectionHom g) (Over.OverMorphism.ext congr(($hf).left))
        have hw : p.map χ ≫ a.hom = a'.hom := by rw [hχ, baseProjectionHom_comp_hom]
        have hg : (baseProjection p Z).map (CostructuredArrow.homMk χ hw) = g :=
          Over.OverMorphism.ext congr(($hχ).left)
        refine ⟨CostructuredArrow.homMk χ hw, ⟨hg ▸ IsHomLift.map _, ?_⟩, fun χ' ⟨h, h'⟩ ↦ ?_⟩
        · exact CostructuredArrow.hom_ext _ _ hχ'
        · have : (baseProjection p Z).map χ' = g := (IsHomLift.eq_of_isHomLift _ g χ').symm
          exact CostructuredArrow.hom_ext _ _ (hu _
            ⟨Over.OverMorphism.ext congr(($this).left), congr(($h').left)⟩) }

/-- Maps of the base change glue if those of the category do. -/
theorem GluesHom.baseProjection {J : GrothendieckTopology C} (hp : p.GluesHom (J.over B)) :
    (baseProjection p Z).GluesHom (J.over Z.left) := by
  intro a b g R hR m hm hmm
  let R' : Sieve (p.obj a.left) := (Sieve.overEquiv (p.obj a.left)).symm
    (Sieve.overEquiv ((p.baseProjection Z).obj a) R)
  have hR' : R' ∈ J.over B (p.obj a.left) := J.overEquiv_symm_mem_over (p.obj a.left) _ hR
  have hmem {c : 𝒳} {φ : c ⟶ a.left} (h : R' (p.map φ)) :
      R ((p.baseProjection Z).map (CostructuredArrow.homMk φ : .mk (p.map φ ≫ a.hom) ⟶ a)) :=
    (Sieve.overEquiv_iff R _).1 h
  have hcongr {c : CostructuredArrow p Z} {φ φ' : c ⟶ a} (e : φ = φ')
      (h : R ((p.baseProjection Z).map φ)) : m c φ h = m c φ' (e ▸ h) := by
    subst e; rfl
  obtain ⟨n, ⟨hn, hn'⟩, hu⟩ := hp (baseProjectionHom g) R' hR'
    (fun c φ h ↦ (m _ _ (hmem h)).left)
    (fun c φ h ↦ Over.OverMorphism.ext (congrArg (fun m ↦ m.left) (hm _ _ (hmem h))))
    (fun c c' ψ φ h ↦ congrArg (fun m ↦ m.left) (hmm _ _ (CostructuredArrow.homMk ψ (by simp) :
      .mk (p.map (ψ ≫ φ) ≫ a.hom) ⟶ .mk (p.map φ ≫ a.hom)) _ (hmem h)))
  refine ⟨CostructuredArrow.homMk n (by rw [hn, baseProjectionHom_comp_hom]),
    ⟨Over.OverMorphism.ext congr(($hn).left), fun c φ h ↦ ?_⟩, fun n' ⟨h, h'⟩ ↦ ?_⟩
  · have h' : R' (p.map φ.left) := R.image_mem_functorPushforward (Over.forget _) h
    let ψ : c ⟶ .mk (p.map φ.left ≫ a.hom) := CostructuredArrow.homMk (𝟙 _) (by simp)
    have e : ψ ≫ CostructuredArrow.homMk φ.left = φ :=
      CostructuredArrow.hom_ext _ _ (Category.id_comp _)
    refine CostructuredArrow.hom_ext _ _ ?_
    rw [← hcongr e (by rw [e]; exact h), ← hmm _ _ ψ _ (hmem h')]
    exact (hn' _ _ h').trans (Category.id_comp _).symm
  · exact CostructuredArrow.hom_ext _ _ (hu _
      ⟨Over.OverMorphism.ext congr(($h).left),
        fun c φ hφ ↦ congrArg (fun m ↦ m.left) (h' _ _ (hmem hφ))⟩)

/-- Objects over `B` that come from `Z`, with their map to `Z`. -/
theorem exists_hom_of_eq_map {X : Over B} {t : Over Z.left} (h : X = (Over.map Z.hom).obj t) :
    ∃ (f : X ⟶ Z) (h' : Over.mk f.left = t), eqToHom h.symm ≫ f = Over.homMk t.hom ∧
      (eqToHom h'.symm).left = (eqToHom h.symm).left := by
  subst h
  exact ⟨Over.homMk t.hom, rfl, Category.id_comp _, rfl⟩

/-- Objects of the base change glue if those of the category do. -/
theorem GluesObj.baseProjection [HasPullbacks C] [p.IsFiberedInGroupoids]
    {J : GrothendieckTopology C} (hp : p.GluesObj (J.over B)) :
    (baseProjection p Z).GluesObj (J.over Z.left) := by
  intro t R hR D hD _
  have : PreservesLimitsOfShape WalkingCospan (Over.map Z.hom ⋙ Over.forget B) :=
    inferInstanceAs (PreservesLimitsOfShape _ (Over.forget Z.left))
  have := preservesLimitsOfShape_of_reflects_of_preserves (J := WalkingCospan) (Over.map Z.hom)
    (Over.forget B)
  let ε : D ⋙ p.baseProjection Z ≅ R.arrows.diagram := eqToIso hD
  let δ (j : R.arrows.category) :
      p.obj ((D ⋙ CostructuredArrow.proj p Z).obj j) ≅ (Over.map Z.hom).obj j.obj.left :=
    Over.isoMk ((Over.forget _).mapIso (ε.app j)) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Z.hom) (Over.w (ε.hom.app j))).trans (Over.w (D.obj j).hom)))
  obtain ⟨b, hb, φ, hφ, hnat⟩ := hp.exists_of_functorPushforward
    ((J.over_map_coverPreserving Z.hom).cover_preserve hR) δ
    fun α ↦ Over.OverMorphism.ext (congrArg (fun m ↦ m.left) (ε.hom.naturality α))
  obtain ⟨f, hf, hf₁, hf₂⟩ := exists_hom_of_eq_map hb
  refine ⟨.mk f, hf, fun j ↦ CostructuredArrow.homMk (φ j) ?_, fun j ↦ ?_, fun j ↦
    IsFiberedInGroupoids.isStronglyCartesian _, fun u ↦ CostructuredArrow.hom_ext _ _ (hnat u)⟩
  · refine (congrArg (· ≫ f) (hφ j)).trans ?_
    rw [Category.assoc, Category.assoc, hf₁]
    exact Over.OverMorphism.ext
      ((congrArg ((ε.hom.app j).left ≫ ·) (Over.w j.obj.hom)).trans (Over.w (ε.hom.app j)))
  · rw [← eqToHom_app hD j]
    exact Over.OverMorphism.ext ((congrArg (fun m ↦ m.left) (hφ j)).trans
      (congrArg (fun m ↦ (ε.hom.app j).left ≫ j.obj.hom.left ≫ m) hf₂.symm))

/-- **Base change of stacks**: the base change of a stack in groupoids is a stack in groupoids. -/
theorem IsStackInGroupoids.baseProjection [HasPullbacks C] {J : GrothendieckTopology C}
    (hp : p.IsStackInGroupoids (J.over B)) :
    (baseProjection p Z).IsStackInGroupoids (J.over Z.left) :=
  have := hp.toIsFiberedInGroupoids
  isStackInGroupoids_of_descent hp.gluesHom.baseProjection hp.gluesObj.baseProjection

/-- Objects over `Z` that agree are objects over `B` that agree, with one map to `Z`. -/
theorem exists_eq_of_mk_eq {X Y : Over B} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : Over.mk f.left = Over.mk g.left) :
    ∃ h' : X = Y, eqToHom h' ≫ g = f ∧ (eqToHom h').left = (eqToHom h).left := by
  have hf : X = (Over.map Z.hom).obj (Over.mk f.left) := by
    change Over.mk X.hom = Over.mk (f.left ≫ Z.hom)
    rw [Over.w f]
  have hg : Y = (Over.map Z.hom).obj (Over.mk g.left) := by
    change Over.mk Y.hom = Over.mk (g.left ≫ Z.hom)
    rw [Over.w g]
  have e : X = Y := hf.trans ((congrArg _ h).trans hg.symm)
  have h₁ : (eqToHom e).left = (eqToHom h).left := by rw [Over.eqToHom_left, Over.eqToHom_left]
  exact ⟨e, Over.OverMorphism.ext ((congrArg (· ≫ g.left) h₁).trans (Over.w (eqToHom h))), h₁⟩

section Products

variable [p.IsFiberedInGroupoids] {a : 𝒳} {x t : CostructuredArrow p Z} {m : x.left ⟶ a}
  (hx : IsLimit (BinaryFan.mk (p.map m) x.hom)) {c : 𝒳} {φ : c ⟶ a} {ψ : c ⟶ t.left}
  (hc : IsLimit (BinaryFan.mk φ ψ))

include hx hc

/-- A product in the base change with the restriction of an object `a` to the product of its base
with `Z` is a product with `a`. -/
theorem exists_isLimit_baseProjection :
    ∃ φ' : .mk (p.map ψ ≫ t.hom) ⟶ x, φ'.left ≫ m = φ ∧
      Nonempty (IsLimit (BinaryFan.mk φ' (CostructuredArrow.homMk ψ : _ ⟶ t))) := by
  obtain ⟨g, hg₁, hg₂⟩ := BinaryFan.IsLimit.lift' hx (p.map φ) (p.map ψ ≫ t.hom)
  obtain ⟨φ', ⟨rfl, hφ'⟩, -⟩ := IsFiberedInGroupoids.existsUnique_lift m φ g hg₁
  refine ⟨CostructuredArrow.homMk φ' hg₂, hφ', BinaryFan.nonempty_isLimit_iff.2 fun z f g ↦ ?_⟩
  obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ :=
    BinaryFan.nonempty_isLimit_iff.1 ⟨hc⟩ z.left (f.left ≫ m) g.left
  have h : p.map χ ≫ p.map ψ ≫ t.hom = z.hom := by
    rw [← Category.assoc, ← p.map_comp, h₂, CostructuredArrow.w g]
  have h₃ : χ ≫ φ' = f.left := by
    refine IsFiberedInGroupoids.hom_ext (p := p) m (BinaryFan.IsLimit.hom_ext hx ?_ ?_)
      (by rw [Category.assoc, hφ', h₁])
    · change p.map _ ≫ p.map m = p.map _ ≫ p.map m
      rw [← p.map_comp, ← p.map_comp, Category.assoc, hφ', h₁]
    · change p.map _ ≫ x.hom = p.map _ ≫ x.hom
      rw [CostructuredArrow.w f, p.map_comp, Category.assoc, ← h]
      exact congrArg (_ ≫ ·) hg₂
  refine ⟨CostructuredArrow.homMk χ h,
    ⟨CostructuredArrow.hom_ext _ _ h₃, CostructuredArrow.hom_ext _ _ h₂⟩,
    fun χ' ⟨h', h''⟩ ↦ CostructuredArrow.hom_ext _ _ (hu _ ⟨?_, congr(($h'').left)⟩)⟩
  rw [← hφ', ← Category.assoc]
  exact congr(($h').left ≫ m)

end Products

end General

section Scheme

variable {B : Scheme.{u}} {𝒳 : Type w} [Category.{v} 𝒳] {p : 𝒳 ⥤ Over B} {Z : Over B}
  {P : MorphismProperty Scheme.{u}}

/-- The diagonal of the base change is representable, with any property of the diagonal. -/
theorem HasSchematicDiagonal.baseProjection (hp : p.HasSchematicDiagonal P) :
    (p.baseProjection Z).HasSchematicDiagonal P := fun a b h ↦ by
  obtain ⟨h', h₁, h₂⟩ := exists_eq_of_mk_eq (f := a.hom) (g := b.hom) h
  obtain ⟨c, φ, ψ, hφψ, hP, hu⟩ := hp a.left b.left h'
  refine ⟨.mk (p.map φ ≫ a.hom), CostructuredArrow.homMk φ,
    CostructuredArrow.homMk ψ (by rw [← hφψ, Category.assoc, h₁]; rfl),
    Over.OverMorphism.ext ((congrArg (_ ≫ ·) h₂.symm).trans congr(($hφψ).left)), hP,
    fun c' φ' ψ' e ↦ ?_⟩
  obtain ⟨χ, ⟨h₃, h₄⟩, hu'⟩ := hu c'.left φ'.left ψ'.left (Over.OverMorphism.ext
    ((congrArg (_ ≫ ·) h₂).trans congr(($e).left)))
  have hχ : p.map χ ≫ p.map φ ≫ a.hom = c'.hom := by
    rw [← Category.assoc, ← p.map_comp, h₃, CostructuredArrow.w φ']
  exact ⟨CostructuredArrow.homMk χ hχ, ⟨CostructuredArrow.hom_ext _ _ h₃,
    CostructuredArrow.hom_ext _ _ h₄⟩, fun χ' ⟨h, h'⟩ ↦ CostructuredArrow.hom_ext _ _
      (hu' _ ⟨congr(($h).left), congr(($h').left)⟩)⟩

variable [p.IsFiberedInGroupoids]

/-- **Base change of a representable morphism**: if the morphism given by an object `a` has a
property, so has that given by the restriction of `a` to the product of its base with `Z`. -/
theorem IsSchematicAt.baseProjection {a : 𝒳} (ha : p.IsSchematicAt P a) {x : CostructuredArrow p Z}
    {m : x.left ⟶ a} (hx : IsLimit (BinaryFan.mk (p.map m) x.hom)) :
    (p.baseProjection Z).IsSchematicAt P x := fun t ↦ by
  obtain ⟨c, φ, ψ, ⟨hc⟩, hP⟩ := ha t.left
  obtain ⟨φ', -, hφ'⟩ := exists_isLimit_baseProjection hx hc
  exact ⟨_, φ', _, hφ', hP⟩

/-- The restriction of an object `a` to a product of its base with `Z`. -/
theorem exists_baseProjection (a : 𝒳) {W : Over B} {w₁ : W ⟶ p.obj a} {w₂ : W ⟶ Z}
    (hW : IsLimit (BinaryFan.mk w₁ w₂)) :
    ∃ (x : CostructuredArrow p Z) (m : x.left ⟶ a) (e : W ≅ p.obj x.left),
      e.hom ≫ p.map m = w₁ ∧ e.hom ≫ x.hom = w₂ ∧
        Nonempty (IsLimit (BinaryFan.mk (p.map m) x.hom)) := by
  obtain ⟨b, m, rfl, hm⟩ := IsFiberedInGroupoids.exists_restrict p a w₁
  obtain rfl : p.map m = w₁ := by simpa using hm
  exact ⟨.mk w₂, m, Iso.refl _, Category.id_comp _, Category.id_comp _, ⟨hW⟩⟩

omit [p.IsFiberedInGroupoids] in
/-- Isomorphisms of `Z` preserve the properties of the morphisms given by the objects of the base
change. -/
theorem IsSchematicAt.map {x : CostructuredArrow p Z} (hx : (p.baseProjection Z).IsSchematicAt P x)
    {Z' : Over B} (σ : Z ≅ Z') :
    (p.baseProjection Z').IsSchematicAt P ((CostructuredArrow.map σ.hom).obj x) := fun t ↦ by
  have : (CostructuredArrow.map (S := p) σ.hom).IsEquivalence :=
    (CostructuredArrow.mapIso σ).isEquivalence_functor
  obtain ⟨t, rfl⟩ : ∃ t₀, (CostructuredArrow.map σ.hom).obj t₀ = t :=
    ⟨(CostructuredArrow.map σ.inv).obj t,
      by rw [← CostructuredArrow.map_comp, σ.inv_hom_id, CostructuredArrow.map_id]⟩
  obtain ⟨c, φ, ψ, hc, hP⟩ := hx t
  exact ⟨_, _, _, BinaryFan.nonempty_isLimit_map (CostructuredArrow.map σ.hom)
    (fun {z} _ ↦ ⟨_, ⟨((CostructuredArrow.map σ.hom).objObjPreimageIso z).symm⟩⟩) hc, hP⟩

end Scheme

section Algebraic

variable {B : Scheme.{u}} {𝒳 : Type w} [Category.{u} 𝒳] {p : 𝒳 ⥤ Over B} {Z : Over B}

/-- **The base change of an algebraic stack is an algebraic stack.** -/
instance [p.IsAlgebraicStack] : (p.baseProjection Z).IsAlgebraicStack where
  __ := IsStackInGroupoids.baseProjection (Z := Z)
    (IsAlgebraicStack.toIsStackInGroupoids (p := p))
  hasSchematicDiagonal := IsAlgebraicStack.hasSchematicDiagonal.baseProjection
  exists_atlas := by
    obtain ⟨a, ha⟩ := IsAlgebraicStack.exists_atlas (p := p)
    have : HasBinaryProducts (Over B) := Over.ConstructProducts.over_binaryProduct_of_pullback
    obtain ⟨x, m, -, -, -, ⟨hx⟩⟩ := exists_baseProjection a (prodIsProd (p.obj a) Z)
    exact ⟨x, ha.baseProjection hx⟩

/-- **Morphisms to the base change are tested on an atlas `a` of the stack**: the morphism given by
an object `t` of the base change has a property that descends along fppf maps if and only if the map
from the product of `t` and `a` to the product of `Z` and the base of `a` has it. -/
theorem isSchematicAt_baseProjection_iff [p.IsFiberedInGroupoids] {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hΔ : p.HasSchematicDiagonal ⊤) {a : 𝒳} (ha : p.IsSchematicAt (@Smooth ⊓ @Surjective) a)
    {W : Over B} {w₁ : W ⟶ p.obj a} {w₂ : W ⟶ Z} (hW : IsLimit (BinaryFan.mk w₁ w₂))
    {t : CostructuredArrow p Z} {c : 𝒳} {φ : c ⟶ a} {ψ : c ⟶ t.left}
    (hc : IsLimit (BinaryFan.mk φ ψ)) {g : p.obj c ⟶ W} (hg₁ : g ≫ w₁ = p.map φ)
    (hg₂ : g ≫ w₂ = p.map ψ ≫ t.hom) : (p.baseProjection Z).IsSchematicAt P t ↔ P g.left := by
  obtain ⟨x, m, e, rfl, rfl, ⟨hx⟩⟩ := exists_baseProjection a hW
  obtain ⟨φ', hφ', ⟨hc'⟩⟩ := exists_isLimit_baseProjection hx hc
  have h : g ≫ e.hom = p.map φ'.left := by
    refine BinaryFan.IsLimit.hom_ext hx ?_ ?_
    · change (g ≫ e.hom) ≫ p.map m = p.map φ'.left ≫ p.map m
      rw [Category.assoc, hg₁, ← p.map_comp, hφ']
    · change (g ≫ e.hom) ≫ x.hom = p.map φ'.left ≫ x.hom
      rw [Category.assoc, hg₂, CostructuredArrow.w φ']
      rfl
  have hP : P g.left ↔ P ((p.baseProjection Z).map φ').left := by
    have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget B).map e.hom))
    change _ ↔ P (p.map φ'.left).left
    rw [← h, Over.comp_left, P.cancel_right_of_respectsIso]
  rw [hP]
  refine ⟨fun ht ↦ ?_, fun h ↦ isSchematicAt_of_atlas hΔ.baseProjection (ha.baseProjection hx)
    (BinaryFan.isLimitFlip hc') h⟩
  obtain ⟨d, δ, ε, ⟨hd⟩, hε⟩ := ht x
  let i := (BinaryFan.isLimitFlip hc').conePointUniqueUpToIso hd
  have hi : i.hom ≫ ε = φ' :=
    (BinaryFan.isLimitFlip hc').conePointUniqueUpToIso_hom_comp hd ⟨.right⟩
  have : IsIso ((p.baseProjection Z).map i.hom).left :=
    inferInstanceAs (IsIso ((p.baseProjection Z ⋙ Over.forget Z.left).map i.hom))
  rw [← hi, Functor.map_comp, Over.comp_left, P.cancel_left_of_respectsIso]
  exact hε

end Algebraic

end CategoryTheory.Functor

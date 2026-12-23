import Canon.AlgebraicTopology.TQFT.TwoDim.Classification

open Set CategoryTheory MonoidalCategory Functor.LaxMonoidal Module Manifold ClosedOrientedManifold
open scoped Manifold ContDiff TensorProduct
noncomputable section
universe u v
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

def ClosedOrientedManifold.Cobordism.IsGluingMaps {n : ℕ}
    {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n} (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂)
    (W : Y₀.Cobordism Y₂) (j₁ : W₁.W → W.W) (j₂ : W₂.W → W.W) : Prop :=
  ContMDiff (𝓑 n) (𝓑 n) ∞ j₁ ∧ Topology.IsClosedEmbedding j₁ ∧
      (∀ p : W₁.W, Function.Injective <| mfderiv (𝓑 n) (𝓑 n) j₁ p) ∧
    ContMDiff (𝓑 n) (𝓑 n) ∞ j₂ ∧ Topology.IsClosedEmbedding j₂ ∧
      (∀ p : W₂.W, Function.Injective <| mfderiv (𝓑 n) (𝓑 n) j₂ p) ∧
    let o := W.orientation
    W₁.orientation.IsPreservedBy o j₁ ∧ W₂.orientation.IsPreservedBy o j₂ ∧
    range j₁ ∪ range j₂ = univ ∧
    (range j₁ ∩ range j₂ = range fun y => j₁ (W₁.inclOut y)) ∧
    ((fun y => j₁ (W₁.inclOut y)) = fun y => j₂ (W₂.inclIn y)) ∧
    (fun y => j₁ (W₁.inclIn y)) = W.inclIn ∧ (fun y => j₂ (W₂.inclOut y)) = W.inclOut

def ClosedOrientedManifold.Cobordism.IsIsotopicRelEnds {n : ℕ}
    {Y₀ Y₁ : ClosedOrientedManifold.{u} n} (W W' : Cobordism Y₀ Y₁) (θ φ : W.W → W'.W) : Prop :=
  ∃ H : unitInterval × W.W → W'.W, Continuous H ∧ (∀ x, H (0, x) = θ x) ∧
    (∀ x, H (1, x) = φ x) ∧ ∀ t, Function.Bijective (fun x => H (t, x)) ∧
      (∀ y, H (t, W.inclIn y) = W'.inclIn y) ∧ ∀ y, H (t, W.inclOut y) = W'.inclOut y

abbrev ClosedOrientedManifold.Cobordism.TwoMorphismClass {n : ℕ}
    {Y₀ Y₁ : ClosedOrientedManifold.{u} n} (W W' : Cobordism Y₀ Y₁) : Type u :=
  Quot fun θ φ : W.TwoMorphism W' => W.IsIsotopicRelEnds W' θ.toDiffeomorph φ.toDiffeomorph

def CircleIndex : Type := ℕ

structure PreTwoCobord (c : StandardCircles.{u}) where
  [bicategory : Bicategory.{u + 1, u + 1} CircleIndex]
  homEquiv : ∀ m n : CircleIndex, (m ⟶ n) ≃ Cobordism (c.obj m) (c.obj n)
  hom₂Equiv : ∀ {m n : CircleIndex} (f g : m ⟶ n),
    (f ⟶ g) ≃ (homEquiv m n f).TwoMorphismClass (homEquiv m n g)
  isGluing : ∀ {l m n : CircleIndex} (f : l ⟶ m) (g : m ⟶ n),
    (homEquiv l m f).IsGluing (homEquiv m n g) (homEquiv l n (f ≫ g))
  isMappingCylinderFun_id : ∀ m : CircleIndex, (homEquiv m m (𝟙 m)).IsMappingCylinderFun id
  hom₂Equiv_comp : ∀ {m n : CircleIndex} {f g h : m ⟶ n} (η : f ⟶ g) (θ : g ⟶ h),
    (homEquiv m n f).IsIsotopicRelEnds (homEquiv m n h) (hom₂Equiv f h (η ≫ θ)).out.toDiffeomorph
      ((hom₂Equiv g h θ).out.toDiffeomorph ∘ (hom₂Equiv f g η).out.toDiffeomorph)
  glueLeft : ∀ {l m n : CircleIndex} (f : l ⟶ m) (g : m ⟶ n),
    (homEquiv l m f).W → (homEquiv l n (f ≫ g)).W
  glueRight : ∀ {l m n : CircleIndex} (f : l ⟶ m) (g : m ⟶ n),
    (homEquiv m n g).W → (homEquiv l n (f ≫ g)).W
  isGluingMaps : ∀ {l m n : CircleIndex} (f : l ⟶ m) (g : m ⟶ n),
    (homEquiv l m f).IsGluingMaps (homEquiv m n g) (homEquiv l n (f ≫ g)) (glueLeft f g)
      (glueRight f g)
  cylinder : ∀ m : CircleIndex,
    Diffeomorph (𝓑 1) (𝓑 1) (c.obj m × unitInterval) (homEquiv m m (𝟙 m)).W ∞
  cylinder_zero : ∀ (m : CircleIndex) y, cylinder m (y, 0) = (homEquiv m m (𝟙 m)).inclIn y
  cylinder_one : ∀ (m : CircleIndex) y, cylinder m (y, 1) = (homEquiv m m (𝟙 m)).inclOut y
  whiskerLeft_isIsotopicRelEnds : ∀ {l m n : CircleIndex} (f : l ⟶ m) {g h : m ⟶ n}
    (η : g ⟶ h), ∃ φ, φ ∘ glueLeft f g = glueLeft f h ∧
      φ ∘ glueRight f g = glueRight f h ∘ (hom₂Equiv g h η).out.toDiffeomorph ∧
      (homEquiv l n (f ≫ g)).IsIsotopicRelEnds (homEquiv l n (f ≫ h))
        (hom₂Equiv _ _ (Bicategory.whiskerLeft f η)).out.toDiffeomorph φ
  whiskerRight_isIsotopicRelEnds : ∀ {l m n : CircleIndex} {f g : l ⟶ m} (η : f ⟶ g)
    (h : m ⟶ n), ∃ φ, φ ∘ glueLeft f h = glueLeft g h ∘ (hom₂Equiv f g η).out.toDiffeomorph ∧
      φ ∘ glueRight f h = glueRight g h ∧
      (homEquiv l n (f ≫ h)).IsIsotopicRelEnds (homEquiv l n (g ≫ h))
        (hom₂Equiv _ _ (Bicategory.whiskerRight η h)).out.toDiffeomorph φ
  associator_isIsotopicRelEnds : ∀ {k l m n : CircleIndex} (f : k ⟶ l) (g : l ⟶ m)
    (h : m ⟶ n), ∃ φ, φ ∘ glueLeft (f ≫ g) h ∘ glueLeft f g = glueLeft f (g ≫ h) ∧
      φ ∘ glueLeft (f ≫ g) h ∘ glueRight f g = glueRight f (g ≫ h) ∘ glueLeft g h ∧
      φ ∘ glueRight (f ≫ g) h = glueRight f (g ≫ h) ∘ glueRight g h ∧
      (homEquiv k n ((f ≫ g) ≫ h)).IsIsotopicRelEnds (homEquiv k n (f ≫ g ≫ h))
        (hom₂Equiv _ _ (Bicategory.associator f g h).hom).out.toDiffeomorph φ
  leftUnitor_isIsotopicRelEnds : ∀ {m n : CircleIndex} (f : m ⟶ n),
    ∃ (e : c.obj m × unitInterval → (homEquiv m n f).W)
      (φ : (homEquiv m n (𝟙 m ≫ f)).W → (homEquiv m n f).W),
      Topology.IsClosedEmbedding e ∧ (∀ y, e (y, 0) = (homEquiv m n f).inclIn y) ∧
      (∀ y s, φ (glueLeft (𝟙 m) f (cylinder m (y, s))) =
        e (y, projIcc 0 1 zero_le_one ((s : ℝ) / 2))) ∧
      (∀ y s, φ (glueRight (𝟙 m) f (e (y, s))) =
        e (y, projIcc 0 1 zero_le_one ((1 + s : ℝ) / 2))) ∧
      (∀ x ∉ range e, φ (glueRight (𝟙 m) f x) = x) ∧
      (homEquiv m n (𝟙 m ≫ f)).IsIsotopicRelEnds (homEquiv m n f)
        (hom₂Equiv _ _ (Bicategory.leftUnitor f).hom).out.toDiffeomorph φ
  rightUnitor_isIsotopicRelEnds : ∀ {m n : CircleIndex} (f : m ⟶ n),
    ∃ (e : c.obj n × unitInterval → (homEquiv m n f).W)
      (φ : (homEquiv m n (f ≫ 𝟙 n)).W → (homEquiv m n f).W),
      Topology.IsClosedEmbedding e ∧ (∀ y, e (y, 0) = (homEquiv m n f).inclOut y) ∧
      (∀ y s, φ (glueRight f (𝟙 n) (cylinder n (y, s))) =
        e (y, projIcc 0 1 zero_le_one ((1 - s : ℝ) / 2))) ∧
      (∀ y s, φ (glueLeft f (𝟙 n) (e (y, s))) =
        e (y, projIcc 0 1 zero_le_one ((1 + s : ℝ) / 2))) ∧
      (∀ x ∉ range e, φ (glueLeft f (𝟙 n) x) = x) ∧
      (homEquiv m n (f ≫ 𝟙 n)).IsIsotopicRelEnds (homEquiv m n f)
        (hom₂Equiv _ _ (Bicategory.rightUnitor f).hom).out.toDiffeomorph φ

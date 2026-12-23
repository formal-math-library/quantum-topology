/-
The classifying stack of a group scheme as the stack of bundles on the base.
-/
import Canon.Lemmas.AlgebraicGeometry.SmoothRelativeDimensionDescent
import Canon.Lemmas.AlgebraicGeometry.StackCriterion.DiagonalLocal
import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Stack

/-!
# The classifying stack of a group scheme

The bundles on the base itself form the classifying stack `BG`. The point with the trivial torsor
presents it: its fibre product with a torsor on `T` is the total space of that torsor. Hence for a
smooth affine group of relative dimension `r` it is an algebraic stack, smooth of dimension `-r`.

## Main results

* `ClassicalLanglands.ClassifyingStack.isSchematicAt_point`: the presentation.
* `ClassicalLanglands.ClassifyingStack.hasSchematicDiagonal_isAffineHom`.
* `ClassicalLanglands.ClassifyingStack.isSmoothOfDimension`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open scoped MonObj

namespace ClassicalLanglands.ClassifyingStack

variable {B : Scheme.{u}} {G : Over B} [GrpObj G]

/-- The projection of the classifying stack to schemes over the base. -/
abbrev toBase (G : Over B) [GrpObj G] : Bun (𝟙_ (Over B)) G ⥤ Over B :=
  Bun.toBase

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

variable (G) in
/-- The trivial torsor on a scheme, as a point of the classifying stack. -/
def trivialOn (S : Over B) : Bun (𝟙_ (Over B)) G :=
  ⟨S, SchemeTorsor.trivial G (𝟙_ (Over B) ⊗ S)⟩

variable (G) in
/-- The presentation of the classifying stack by the base. -/
def point : Bun (𝟙_ (Over B)) G :=
  trivialOn G (𝟙_ (Over B))

/-- A map to the group that turns the action into right multiplication gives an equivariant map
to a trivial torsor. -/
def toTrivial {Y' Y : Over B} (Q : SchemeTorsor G Y') (f : Y' ⟶ Y) (g : Q.tot ⟶ G)
    (hg : Q.act ≫ g = (fst Q.tot G ≫ g) * snd Q.tot G) :
    SchemeTorsor.MapOver f Q (SchemeTorsor.trivial G Y) :=
  have ha : Q.act ≫ lift (Q.proj ≫ f) g = lift (fst Q.tot G ≫ lift (Q.proj ≫ f) g) (snd _ G) ≫
      (SchemeTorsor.trivial G Y).act := by
    change _ = lift (fst Q.tot G ≫ lift (Q.proj ≫ f) g) (snd _ G) ≫
      lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst _ _ ≫ snd Y G) * snd _ _)
    apply CartesianMonoidalCategory.hom_ext
    · simp [reassoc_of% Q.act_proj]
    · simp [MonObj.comp_mul, hg]
  { hom := lift (Q.proj ≫ f) g
    isPullback := SchemeTorsor.isPullback_of_equivariant (P := SchemeTorsor.trivial G Y) (Q := Q)
      (f := f) _ (lift_fst _ _) ha
    act_hom := ha }

/-- An equivariant map to a trivial torsor turns the action into right multiplication. -/
theorem act_comp_snd {Y' Y : Over B} {Q : SchemeTorsor G Y'} {f : Y' ⟶ Y}
    (e : SchemeTorsor.MapOver f Q (SchemeTorsor.trivial G Y)) {m : Q.tot ⟶ Y ⊗ G}
    (hm : m = e.hom) :
    Q.act ≫ m ≫ snd Y G = (fst Q.tot G ≫ m ≫ snd Y G) * snd Q.tot G := by
  have := e.act_hom
  rw [← hm] at this
  change Q.act ≫ m = lift (fst Q.tot G ≫ m) (snd _ G) ≫
    lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst _ _ ≫ snd Y G) * snd _ _) at this
  rw [reassoc_of% this]
  simp [MonObj.comp_mul]

/-- A trivial torsor maps to the trivial torsor on the base. -/
def trivialToPoint (S : Over B) : trivialOn G S ⟶ point G where
  base := toUnit S
  map := toTrivial _ _ (snd _ G) (by
    change lift (fst ((_ ⊗ S) ⊗ G) G ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫ snd _ G =
      (fst ((𝟙_ (Over B) ⊗ S) ⊗ G) G ≫ snd _ G) * snd ((𝟙_ (Over B) ⊗ S) ⊗ G) G
    simp)

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] [GrpObj G] in
/-- Two maps to a scheme times the base agree when their parts in the scheme do. -/
theorem hom_ext_unit {T X : Over B} {f g : X ⟶ 𝟙_ (Over B) ⊗ T} (h : f ≫ snd _ _ = g ≫ snd _ _) :
    f = g :=
  CartesianMonoidalCategory.hom_ext _ _ (toUnit_unique _ _) h

/-- The orbit map from the trivial torsor on the total space of a torsor to the torsor. -/
def orbitMap (t : Bun (𝟙_ (Over B)) G) : trivialOn G t.torsor.tot ⟶ t where
  base := t.torsor.proj ≫ snd _ _
  map :=
    have hw : (lift (fst _ G ≫ snd (𝟙_ (Over B)) _) (snd _ _) ≫ t.torsor.act) ≫ t.torsor.proj =
        fst _ G ≫ (𝟙_ (Over B)) ◁ (t.torsor.proj ≫ snd _ _) := by
      refine hom_ext_unit ?_
      rw [Category.assoc, Category.assoc, reassoc_of% t.torsor.act_proj, lift_fst_assoc]
      simp [leftUnitor_hom]
    have ha : (SchemeTorsor.trivial G (𝟙_ (Over B) ⊗ t.torsor.tot)).act ≫
          lift (fst _ G ≫ snd (𝟙_ (Over B)) _) (snd _ _) ≫ t.torsor.act =
        lift (fst _ _ ≫ lift (fst _ G ≫ snd (𝟙_ (Over B)) _) (snd _ _) ≫ t.torsor.act)
          (snd _ _) ≫ t.torsor.act := by
      change lift (fst ((_ ⊗ t.torsor.tot) ⊗ G) G ≫ fst _ _)
        ((fst _ _ ≫ snd _ _) * snd _ _) ≫
          lift (fst (𝟙_ (Over B) ⊗ t.torsor.tot) G ≫ snd (𝟙_ (Over B)) _) (snd _ G) ≫ t.torsor.act =
        lift (fst ((_ ⊗ t.torsor.tot) ⊗ G) G ≫
          lift (fst (𝟙_ (Over B) ⊗ t.torsor.tot) G ≫ snd (𝟙_ (Over B)) _) (snd _ G) ≫ t.torsor.act)
          (snd _ _) ≫ t.torsor.act
      simp only [comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc]
      exact t.torsor.action.act_mul _ _ _
    { hom := lift (fst _ G ≫ snd (𝟙_ (Over B)) _) (snd _ _) ≫ t.torsor.act
      isPullback := SchemeTorsor.isPullback_of_equivariant _ hw ha
      act_hom := ha }

set_option backward.isDefEq.respectTransparency.types false in
/-- The trivial torsor on the total space of `t` is the product of `t` and the presentation. -/
theorem exists_isLimit (t : Bun (𝟙_ (Over B)) G) :
    Nonempty (IsLimit (BinaryFan.mk (trivialToPoint (G := G) t.torsor.tot) (orbitMap t))) := by
  have hex : ∀ (c : Bun (𝟙_ (Over B)) G) (φ : c ⟶ point G) (ψ : c ⟶ t),
      ∃! χ : c ⟶ trivialOn G t.torsor.tot,
        χ ≫ trivialToPoint _ = φ ∧ χ ≫ orbitMap t = ψ := by
    intro c φ ψ
    let m : c.torsor.tot ⟶ (𝟙_ (Over B) ⊗ 𝟙_ (Over B)) ⊗ G := φ.map.hom
    let g : c.torsor.tot ⟶ G := m ≫ snd _ G
    have hg : c.torsor.act ≫ g = (fst c.torsor.tot G ≫ g) * snd _ G :=
      act_comp_snd φ.map (m := m) rfl
    have hm : IsPullback m c.torsor.proj (fst (𝟙_ (Over B) ⊗ 𝟙_ (Over B)) G)
      ((𝟙_ (Over B)) ◁ φ.base) := φ.map.isPullback
    let s : 𝟙_ (Over B) ⊗ c.base ⟶ c.torsor.tot :=
      hm.lift (lift ((𝟙_ (Over B)) ◁ φ.base) 1) (𝟙 (𝟙_ (Over B) ⊗ c.base)) (by rw [lift_fst]; simp)
    have hs₁ : s ≫ g = 1 := by
      change s ≫ m ≫ snd _ G = 1
      rw [IsPullback.lift_fst_assoc, lift_snd]
    have hs₂ : s ≫ c.torsor.proj = 𝟙 (𝟙_ (Over B) ⊗ c.base) := IsPullback.lift_snd _ _ _ _
    let b : c.base ⟶ t.torsor.tot := lift (toUnit _) (𝟙 _) ≫ s ≫ ψ.map.hom
    have hX : snd (𝟙_ (Over B)) c.base ≫ lift (toUnit _) (𝟙 _) = 𝟙 (𝟙_ (Over B) ⊗ c.base) :=
      hom_ext_unit (by simp)
    have hX' : lift (toUnit c.base) (𝟙 c.base) ≫ snd (𝟙_ (Over B)) c.base = 𝟙 _ := lift_snd _ _
    have hb : b ≫ t.torsor.proj ≫ snd _ _ = ψ.base := by
      simp only [b, Category.assoc]
      rw [reassoc_of% ψ.map.isPullback.w, reassoc_of% hs₂, whiskerLeft_snd, reassoc_of% hX']
    have hunit : lift (c.torsor.proj ≫ s) g ≫ c.torsor.act = 𝟙 c.torsor.tot := by
      apply hm.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · exact hom_ext_unit (toUnit_unique _ _)
        · simp only [Category.assoc, Category.id_comp]
          change _ ≫ c.torsor.act ≫ g = g
          rw [hg, MonObj.comp_mul, lift_fst_assoc, lift_snd, Category.assoc, hs₁,
            MonObj.comp_one, one_mul]
      · rw [Category.assoc, c.torsor.act_proj, lift_fst_assoc, Category.assoc, hs₂,
          Category.comp_id, Category.id_comp]
    let χ : c ⟶ trivialOn G t.torsor.tot :=
      { base := b
        map := toTrivial c.torsor _ g hg }
    refine ⟨χ, ⟨Bun.Hom.ext' (toUnit_unique _ _) ?_, Bun.Hom.ext' hb ?_⟩, ?_⟩
    · change lift (c.torsor.proj ≫ (𝟙_ (Over B)) ◁ b) g ≫
        lift (fst (𝟙_ (Over B) ⊗ t.torsor.tot) G ≫ (𝟙_ (Over B)) ◁ toUnit t.torsor.tot)
          (snd _ G) = m
      apply CartesianMonoidalCategory.hom_ext
      · exact hom_ext_unit (toUnit_unique _ _)
      · simp [g]
    · change lift (c.torsor.proj ≫ (𝟙_ (Over B)) ◁ b) g ≫
        lift (fst (𝟙_ (Over B) ⊗ t.torsor.tot) G ≫ snd (𝟙_ (Over B)) _) (snd _ G) ≫
          t.torsor.act = ψ.map.hom
      have e : lift (c.torsor.proj ≫ (𝟙_ (Over B)) ◁ b) g ≫
          lift (fst _ G ≫ snd (𝟙_ (Over B)) _) (snd _ _) =
          lift ((c.torsor.proj ≫ s) ≫ ψ.map.hom) g := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst, lift_fst_assoc, whiskerLeft_snd, b,
            reassoc_of% hX]
        · simp
      rw [reassoc_of% e]
      have := congrArg (lift (c.torsor.proj ≫ s) g ≫ ·) ψ.map.act_hom
      simp only [comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc] at this ⊢
      rw [← this, reassoc_of% hunit]
    · rintro χ' ⟨h₁, h₂⟩
      let n : c.torsor.tot ⟶ (𝟙_ (Over B) ⊗ t.torsor.tot) ⊗ G := χ'.map.hom
      have hn₁ : n ≫ snd _ G = g := by
        have : n ≫ lift (fst (𝟙_ (Over B) ⊗ t.torsor.tot) G ≫
            (𝟙_ (Over B)) ◁ toUnit t.torsor.tot) (snd _ G) = m :=
          congrArg (fun f ↦ f.map.hom) h₁
        simp [g, ← this]
      have hn₂ : n ≫ lift (fst (𝟙_ (Over B) ⊗ t.torsor.tot) G ≫ snd (𝟙_ (Over B)) _) (snd _ G) ≫
          t.torsor.act = ψ.map.hom :=
        congrArg (fun f ↦ f.map.hom) h₂
      let k : c.base ⟶ t.torsor.tot := χ'.base
      have hn₃ : n ≫ fst _ G = c.torsor.proj ≫ (𝟙_ (Over B)) ◁ k := χ'.map.isPullback.w
      have hb' : k = b := by
        change _ = _ ≫ _ ≫ _
        rw [← hn₂, reassoc_of% (show s ≫ n ≫ lift (fst (𝟙_ (Over B) ⊗ t.torsor.tot) G ≫
            snd (𝟙_ (Over B)) _) (snd _ G) = lift (snd _ _ ≫ k) 1 by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, lift_fst, reassoc_of% hn₃, reassoc_of% hs₂, whiskerLeft_snd]
          · simp only [Category.assoc, lift_snd, hn₁, hs₁]),
          t.torsor.action.act_one_point, reassoc_of% hX']
      refine Bun.Hom.ext' hb' ?_
      change n = lift (c.torsor.proj ≫ (𝟙_ (Over B)) ◁ b) g
      apply CartesianMonoidalCategory.hom_ext
      · rw [hn₃, hb', lift_fst]
      · rw [hn₁, lift_snd]
  choose χ hχ hχu using hex
  exact ⟨BinaryFan.IsLimit.mk _ (fun a b ↦ χ _ a b) (fun a b ↦ (hχ _ a b).1)
    (fun a b ↦ (hχ _ a b).2) (fun a b m h₁ h₂ ↦ hχu _ a b m ⟨h₁, h₂⟩)⟩

/-- The presentation is representable with every property of the projections of torsors. -/
theorem isSchematicAt_point (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    (hP : ∀ {Y : Over B} (Q : SchemeTorsor G Y), P Q.proj.left) :
    (toBase G).IsSchematicAt P (point G) := fun t ↦ by
  refine ⟨_, _, _, exists_isLimit t, ?_⟩
  have : IsIso (snd (𝟙_ (Over B)) t.base) :=
    ⟨lift (toUnit _) (𝟙 _), hom_ext_unit (by simp), lift_snd _ _⟩
  have : IsIso (snd (𝟙_ (Over B)) t.base).left :=
    inferInstanceAs (IsIso ((Over.forget B).map (snd (𝟙_ (Over B)) t.base)))
  change P (t.torsor.proj.left ≫ (snd (𝟙_ (Over B)) t.base).left)
  exact (P.cancel_right_of_respectsIso _ _).2 (hP t.torsor)

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- The projection of a torsor under a smooth group of relative dimension `r` is smooth of
relative dimension `r`. -/
theorem smoothOfRelativeDimension_proj {r : ℕ} [SmoothOfRelativeDimension r G.hom] {Y : Over B}
    (Q : SchemeTorsor G Y) : SmoothOfRelativeDimension r Q.proj.left := by
  have := Q.surjective
  have := Q.flat
  have := Q.locallyOfFinitePresentation
  refine SmoothOfRelativeDimension.of_isPullback_of_surjective (f := Q.proj.left) (g := Q.proj.left)
    (Q.isPullback.map (Over.forget B)) ?_
  change SmoothOfRelativeDimension r (fst Q.tot G).left
  rw [Over.fst_left]
  exact (smoothOfRelativeDimension_isStableUnderBaseChange r).of_isPullback
    (IsPullback.of_hasPullback Q.tot.hom G.hom).flip ‹_›

/-- The classifying stack of an affine group has affine diagonal. -/
theorem hasSchematicDiagonal_isAffineHom [IsAffineHom G.hom] :
    (toBase G).HasSchematicDiagonal @IsAffineHom :=
  have := MorphismProperty.IsStableUnderBaseChange.inf (P := @Surjective.{u}) (Q := @Flat)
  have := MorphismProperty.IsStableUnderBaseChange.inf (P := @Surjective.{u} ⊓ @Flat)
    (Q := @LocallyOfFinitePresentation)
  have := MorphismProperty.IsStableUnderBaseChange.inf (P := @IsAffineHom.{u})
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
  Functor.hasSchematicDiagonal_isAffineHom_of_atlas (x := point G) Bun.gluesHom_fppf
    isTerminalTensorUnit (isSchematicAt_point _ fun Q ↦
      ⟨Q.isAffineHom_proj, ⟨Q.surjective, Q.flat⟩, Q.locallyOfFinitePresentation⟩)

/-- The presentation of the classifying stack of a smooth group is a smooth surjection. -/
theorem isSchematicAt_smooth_surjective {r : ℕ} [SmoothOfRelativeDimension r G.hom] :
    (toBase G).IsSchematicAt (@Smooth ⊓ @Surjective) (point G) :=
  have := MorphismProperty.IsStableUnderBaseChange.inf (P := @Smooth.{u}) (Q := @Surjective)
  isSchematicAt_point _ fun Q ↦
    ⟨have := smoothOfRelativeDimension_proj (r := r) Q
     SmoothOfRelativeDimension.smooth r Q.proj.left, Q.surjective⟩

/-- **`BG` of a smooth affine group is an algebraic stack.** -/
theorem isAlgebraicStack [IsAffineHom G.hom] {r : ℕ} [SmoothOfRelativeDimension r G.hom] :
    (toBase G).IsAlgebraicStack where
  toIsStackInGroupoids := Bun.isStackInGroupoids
  hasSchematicDiagonal := fun a b h ↦ by
    obtain ⟨c, φ, ψ, e, -, hu⟩ := hasSchematicDiagonal_isAffineHom (G := G) a b h
    exact ⟨c, φ, ψ, e, trivial, hu⟩
  exists_atlas := ⟨point G, isSchematicAt_smooth_surjective (r := r)⟩

/-- **`BG` is smooth of dimension `- dim G`.** -/
theorem isSmoothOfDimension {r : ℕ} [SmoothOfRelativeDimension r G.hom] :
    (toBase G).IsSmoothOfDimension (-(r : ℤ)) := by
  have : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension.{u} r) :=
    smoothOfRelativeDimension_isStableUnderBaseChange r
  have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{u} r) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact ⟨point G, isSchematicAt_smooth_surjective (r := r), fun u ↦ ⟨point G, 𝟙 _, r, 0,
    inferInstanceAs (IsOpenImmersion (𝟙 B)), ⟨u, rfl⟩,
    isSchematicAt_point _ fun Q ↦ smoothOfRelativeDimension_proj Q,
    inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 B)), by simp⟩⟩

/-- Translation of the trivial torsor on the base by a point of the group. -/
def translate (g : 𝟙_ (Over B) ⟶ G) : point G ⟶ point G where
  base := 𝟙 _
  map := toTrivial _ _ ((toUnit _ ≫ g) * snd _ G) (by
    change lift (fst ((_ ⊗ 𝟙_ (Over B)) ⊗ G) G ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫
        ((toUnit _ ≫ g) * snd _ G) =
      (fst ((𝟙_ (Over B) ⊗ 𝟙_ (Over B)) ⊗ G) G ≫ ((toUnit _ ≫ g) * snd _ G)) *
        snd ((𝟙_ (Over B) ⊗ 𝟙_ (Over B)) ⊗ G) G
    simp [MonObj.comp_mul]
    exact (mul_assoc _ _ _).symm)

/-- Only the unit translates as the identity. -/
theorem translate_eq_id_iff (g : 𝟙_ (Over B) ⟶ G) : translate g = 𝟙 (point G) ↔ g = 1 := by
  constructor
  · intro h
    have h' : lift (fst (𝟙_ (Over B) ⊗ 𝟙_ (Over B)) G ≫ (𝟙_ (Over B)) ◁ 𝟙 _)
        ((toUnit _ ≫ g) * snd _ G) = 𝟙 _ := congrArg (fun f ↦ f.map.hom) h
    have := congrArg (lift (lift (𝟙 _) (𝟙 _)) (1 : 𝟙_ (Over B) ⟶ G) ≫ · ≫ snd _ G) h'
    simpa [MonObj.comp_mul] using this
  · rintro rfl
    refine Bun.Hom.ext' rfl ?_
    change lift (fst (𝟙_ (Over B) ⊗ 𝟙_ (Over B)) G ≫ (𝟙_ (Over B)) ◁ 𝟙 _)
      ((toUnit _ ≫ 1) * snd _ G) = 𝟙 _
    simp

end ClassicalLanglands.ClassifyingStack

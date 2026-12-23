import Canon.AlgebraicGeometry.Stack.BunG.Parabolic
import Canon.RT.Witnesses.AlgebraicGeometry.Stack.BunG.Stability
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.PUnit

noncomputable section

universe u

open CategoryTheory Limits
open MonoidalCategory AlgebraicGeometry

attribute [local instance]
  Over.grpObjMkPullbackSnd

namespace ParabolicSanity

/-- In the fibre of `C → pt` every morphism of `C` lies over the identity. -/
def starFiberHom {A : Type} [Category A] (v w : (Functor.star A).Fiber ⟨⟨⟩⟩)
    (φ : v.1 ⟶ w.1) : v ⟶ w :=
  ⟨φ, IsHomLift.of_fac _ _ _ v.2 w.2 (Subsingleton.elim _ _)⟩

/-- A stack over a point with two isomorphic objects (the codiscrete groupoid on `Bool`) has a
single point: points are isomorphism classes, not objects.
Catalogue: rt-def-fq-points-stack. -/
theorem subsingleton_fiberIsoClasses_codiscrete : Subsingleton
    ((Functor.star (Codiscrete Bool)).FiberIsoClasses ⟨⟨⟩⟩) := by
  refine ⟨fun v w ↦ ?_⟩
  rw [← toSkeleton_fromSkeleton_obj v, ← toSkeleton_fromSkeleton_obj w,
    toSkeleton_eq_toSkeleton_iff]
  exact ⟨{ hom := starFiberHom _ _ ⟨⟩
           inv := starFiberHom _ _ ⟨⟩
           hom_inv_id := Functor.Fiber.hom_ext (Subsingleton.elim _ _)
           inv_hom_id := Functor.Fiber.hom_ext (Subsingleton.elim _ _) }⟩

/-- A stack over a point with two non-isomorphic objects (`Discrete Bool`) has two points.
Catalogue: rt-def-fq-points-stack. -/
theorem nontrivial_fiberIsoClasses_discrete : Nontrivial
    ((Functor.star (Discrete Bool)).FiberIsoClasses ⟨⟨⟩⟩) := by
  refine ⟨⟨toSkeleton (Functor.Fiber.mk (a := (⟨true⟩ : Discrete Bool)) rfl),
    toSkeleton (Functor.Fiber.mk (a := (⟨false⟩ : Discrete Bool)) rfl), fun heq ↦ ?_⟩⟩
  obtain ⟨φ⟩ := toSkeleton_eq_toSkeleton_iff.mp heq
  simpa using Discrete.eq_of_hom (Functor.Fiber.fiberInclusion.map φ.hom)

/-- Only the objects over `T` count: `Discrete Bool` over itself has one point over `true`.
Catalogue: rt-def-fq-points-stack. -/
theorem subsingleton_fiberIsoClasses_id : Subsingleton
    ((𝟭 (Discrete Bool)).FiberIsoClasses ⟨true⟩) := by
  refine ⟨fun v w ↦ ?_⟩
  rw [← toSkeleton_fromSkeleton_obj v, ← toSkeleton_fromSkeleton_obj w]
  congr 1
  apply Subtype.ext
  exact ((fromSkeleton _).obj v).2.trans ((fromSkeleton _).obj w).2.symm

section Trivial

open scoped MonObj
open CartesianMonoidalCategory

variable {D : Type*} [Category D] [CartesianMonoidalCategory D]
variable (G V : D) [GrpObj G]

/-- `G` acts on `G ⊗ Y` by left multiplication on the first factor. -/
abbrev leftModObj :
    ModObj G (G ⊗ V) where
  smul := (α_ G G V).inv ≫ μ ▷ V
  one_smul := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftUnitor_hom, MonObj.mul_eq_mul,
      MonObj.one_eq_one, MonObj.comp_mul, MonObj.comp_one]
  mul_smul := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [mul_assoc, MonObj.mul_eq_mul,
      MonObj.comp_mul]

attribute [local instance] ParabolicSanity.leftModObj

/-- The left action, unfolded. -/
lemma left_smul :
    ModObj.smul (M := G) (X := G ⊗ V) = (α_ G G V).inv ≫ μ ▷ V :=
  rfl

/-- The left action preserves the projection to `Y`. -/
lemma left_smul_snd :
    ModObj.smul (M := G) (X := G ⊗ V) ≫ snd G V = snd G (G ⊗ V) ≫ snd G V := by
  simp [left_smul]

/-- The shear map `(g, h, y) ↦ ((g h, y), (h, y))` is an isomorphism. -/
lemma isIso_left_shear [HasPullbacks D] :
    IsIso (pullback.lift (ModObj.smul (M := G) (X := G ⊗ V)) (snd G (G ⊗ V))
      (left_smul_snd G V)) := by
  refine ⟨lift ((pullback.fst (snd G V) (snd G V) ≫ fst G V) *
      (pullback.snd (snd G V) (snd G V) ≫ fst G V)⁻¹) (pullback.snd _ _), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext <;> simp only [Category.assoc, Category.id_comp,
      lift_fst, lift_snd, MonObj.comp_mul, GrpObj.comp_inv, pullback.lift_fst_assoc,
      pullback.lift_snd_assoc, pullback.lift_snd]
    simp [left_smul, MonObj.comp_mul, MonObj.mul_eq_mul]
  · apply pullback.hom_ext <;>
      simp only [Category.assoc, Category.id_comp, lift_snd, pullback.lift_fst,
        pullback.lift_snd]
    apply CartesianMonoidalCategory.hom_ext; swap
    · simp [pullback.condition, left_smul]
    · simp [left_smul, MonObj.comp_mul, MonObj.mul_eq_mul]

variable {G V}

/-- A map `Y → Y'` induces a `G`-equivariant `G ⊗ Y → G ⊗ Y'`. -/
lemma smul_whiskerLeft {V₁ : D} (k : V ⟶ V₁) :
    ModObj.smul (M := G) (X := G ⊗ V) ≫ (G ◁ k) =
      (𝟙 G ⊗ₘ (G ◁ k)) ≫ ModObj.smul (M := G) (X := G ⊗ V₁) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [left_smul, MonObj.comp_mul,
    MonObj.mul_eq_mul]

/-- Right multiplication `(g, y) ↦ (g c(y), y)` by a section `c : Y → G`. -/
def rightMul (m : V ⟶ G) : G ⊗ V ⟶ G ⊗ V :=
  lift (fst G V * (snd G V ≫ m)) (snd G V)

@[reassoc (attr := simp)]
lemma rightMul_snd (m : V ⟶ G) : rightMul m ≫ snd G V = snd G V := by
  rw [rightMul, lift_snd]

@[reassoc (attr := simp)]
lemma rightMul_fst (m : V ⟶ G) : rightMul m ≫ fst G V = fst G V * (snd G V ≫ m) := by
  rw [rightMul, lift_fst]

lemma rightMul_comp_inv (m : V ⟶ G) : rightMul m ≫ rightMul m⁻¹ = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [rightMul, mul_assoc, MonObj.comp_mul,
    GrpObj.comp_inv]

instance (m : V ⟶ G) : IsIso (rightMul m) := by
  refine ⟨rightMul m⁻¹, rightMul_comp_inv m, ?_⟩
  simpa using rightMul_comp_inv m⁻¹

/-- Right multiplication commutes with the left action. -/
lemma smul_rightMul (m : V ⟶ G) :
    ModObj.smul (M := G) (X := G ⊗ V) ≫ rightMul m =
      (G ◁ rightMul m) ≫ ModObj.smul (M := G) (X := G ⊗ V) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [left_smul, rightMul, mul_assoc,
    MonObj.comp_mul, MonObj.mul_eq_mul]

instance (m : V ⟶ G) : IsModHom G (rightMul m) := ⟨smul_rightMul m⟩

variable {K : Scheme.{u}} (H Q : Over K) [GrpObj H]

/-- `𝒢 ×_Z W → W` is surjective (it has the unit section). -/
lemma surjective_snd : Surjective (snd H Q).left := by
  rw [Over.snd_left]
  let e : Q.left ⟶ pullback H.hom Q.hom :=
    pullback.lift (Q.hom ≫ (η[H]).left) (𝟙 Q.left) (by simp)
  have he : e ≫ pullback.snd H.hom Q.hom = 𝟙 Q.left := pullback.lift_snd _ _ _
  have : Surjective (e ≫ pullback.snd H.hom Q.hom) := by
    rw [he]
    infer_instance
  exact Surjective.of_comp e _

/-- The trivial `𝒢`-torsor `𝒢 ×_Z W → W`, for `𝒢` flat and locally of finite
presentation. -/
def trivialTorsor [Flat H.hom] [LocallyOfFinitePresentation H.hom] : Scheme.Torsor H Q where
  tot := H ⊗ Q
  proj := snd H Q
  smul_proj := left_smul_snd H Q
  isIso_act := isIso_left_shear H Q
  flat := by
    rw [Over.snd_left]
    infer_instance
  surjective := surjective_snd H Q
  locallyOfFinitePresentation := by
    rw [Over.snd_left]
    infer_instance

end Trivial

section Parabolic

variable {Y K : Scheme.{u}} {r : Y ⟶ K} {H Q : Over Y}
variable [GrpObj H] [GrpObj Q] {ρ : Q ⟶ H}
variable {x : K ⟶ Y} {hx : x ≫ r = 𝟙 K}

attribute [local instance] ParabolicSanity.leftModObj in
/-- Degenerate case `B = 𝒢`, `i = 𝟙`: the trivial `𝒢`-bundle `𝒢 ×_X X_T` carries at every section
`y` the tautological reduction, the trivial torsor `𝒢 × T` over `y` with `E → P` the inclusion
`𝒢 × y_T` of the fibre.
Catalogue: rt-def-parabolic-structure. -/
theorem exists_parabolicStructure_id_trivial
    [Flat H.hom] [LocallyOfFinitePresentation H.hom] (U : Over K) :
    ∃ s : Bun.ParabolicStructure (𝟙 H) x hx ⟨U, trivialTorsor H ((Over.pullback r).obj U)⟩,
      s.torsor = trivialTorsor H (Over.mk (U.hom ≫ x)) :=
  ⟨{  torsor := trivialTorsor H (Over.mk (U.hom ≫ x))
      map := H ◁ Bun.fibreSection x hx U
      map_proj :=
        CartesianMonoidalCategory.whiskerLeft_snd _ _
      smul_map := smul_whiskerLeft (G := H) _ }, rfl⟩

/-- Reductions compose: a reduction `E' → E` of the `B`-torsor of a parabolic structure to
`B' → B` is a reduction of `P_y` to `B'` along `B' → B → 𝒢`.
Catalogue: rt-def-parabolic-structure. -/
theorem nonempty_parabolicStructure_comp {Q' : Over Y} [GrpObj Q'] (κ : Q' ⟶ Q)
    {P : Bun r H} (s : Bun.ParabolicStructure ρ x hx P)
    (t : Scheme.Torsor Q' (Over.mk (P.base.hom ≫ x))) (g : t.tot ⟶ s.torsor.tot)
    (hg : g ≫ s.torsor.proj = t.proj)
    (hact : ModObj.smul (M := Q') (X := t.tot) ≫ g =
      (κ ⊗ₘ g) ≫ ModObj.smul (M := Q) (X := s.torsor.tot)) :
    Nonempty (Bun.ParabolicStructure (κ ≫ ρ) x hx P) :=
  ⟨{  torsor := t
      map := g ≫ s.map
      map_proj := by
        rw [Category.assoc, s.map_proj, reassoc_of% hg]
      smul_map := by
        rw [reassoc_of% hact, s.smul_map, ← Category.assoc, tensorHom_comp_tensorHom] }⟩

open scoped MonObj in
attribute [local instance] ParabolicSanity.leftModObj in
/-- `η : 𝟙 → G` and any `W → P` intertwine the unit's action on `𝟙 ⊗ W` with the
action of `G` on `P`. -/
lemma smul_snd_comp {D : Type*} [Category D] [CartesianMonoidalCategory D] {A E Z : D}
    [GrpObj A] [ModObj A E] (v : Z ⟶ E) :
    ((α_ (𝟙_ D) (𝟙_ D) Z).inv ≫ μ ▷ Z) ≫ (CartesianMonoidalCategory.snd _ _ ≫ v) =
      (η[A] ⊗ₘ (CartesianMonoidalCategory.snd _ _ ≫ v)) ≫ ModObj.smul (M := A) (X := E) := by
  have unit_act : η[A] ▷ E ≫ ModObj.smul (M := A) (X := E) = (λ_ _).hom := by
    simp
  rw [tensorHom_def']
  simp only [Category.assoc]
  rw [unit_act, leftUnitor_naturality]; simp [CartesianMonoidalCategory.leftUnitor_hom]

instance : Flat (𝟙_ (Over Y)).hom := inferInstanceAs (Flat (𝟙 Y))

instance : LocallyOfFinitePresentation (𝟙_ (Over Y)).hom :=
  inferInstanceAs (LocallyOfFinitePresentation (𝟙 Y))

open scoped MonObj in
attribute [local instance] ParabolicSanity.leftModObj in
/-- The reduction lives on the fibre at `y`: for the unit group scheme `B = 𝟙` (`i = η`), a
section `s` of `P` over `y_T : T → X_T` alone gives a parabolic structure at `y` (the trivial
`𝟙`-torsor over `y` with `E → P` the section). A reduction of all of `P` on `X_T` would need a
section of `P` over the whole of `X_T`.
Catalogue: rt-def-parabolic-structure. -/
theorem nonempty_parabolicStructure_unit {P : Bun r H}
    (v : Over.mk (P.base.hom ≫ x) ⟶ P.torsor.tot)
    (hv : v ≫ P.torsor.proj = Bun.fibreSection x hx P.base) :
    Nonempty (Bun.ParabolicStructure η[H] x hx P) :=
  ⟨{  torsor := trivialTorsor (𝟙_ (Over Y)) (Over.mk (P.base.hom ≫ x))
      map := CartesianMonoidalCategory.snd _ _ ≫ v
      map_proj := (Category.assoc _ _ _).trans (congrArg _ hv)
      smul_map := by
        change ((α_ _ _ _).inv ≫ μ ▷ _) ≫ _ = _
        exact smul_snd_comp v }⟩

variable {J : Type*} {z : J → (K ⟶ Y)} {hz : ∀ j, z j ≫ r = 𝟙 K}

/-- With no marked points, `Bun_{G,∅} → Bun_G` is an equivalence.
Catalogue: rt-con-moduli-stack-parabolic-g-bundles. -/
theorem forget_isEquivalence_of_isEmpty [IsEmpty J] :
    (BunParabolic.forget (i := ρ) (y := z) (hy := hz)).IsEquivalence where
  faithful := ⟨fun heq ↦ BunParabolic.Hom.ext heq (funext isEmptyElim)⟩
  full := ⟨fun g ↦
    ⟨{  bundle := g
        parabolic := isEmptyElim
        isModHom := isEmptyElim
        map_comm := isEmptyElim }, rfl⟩⟩
  essSurj := ⟨fun c ↦ ⟨⟨c, isEmptyElim⟩, ⟨Iso.refl _⟩⟩⟩

/-- When the reduction maps are monomorphisms (`B ↪ G`), a morphism of `Bun_{G,(y_j)}` is
determined by its underlying morphism of `Bun_G`: parabolic structures add no automorphisms.
Catalogue: rt-con-moduli-stack-parabolic-g-bundles. -/
theorem forget_map_injective {P P' : BunParabolic ρ z hz}
    (hmono : ∀ j, Mono (P'.parabolic j).map) {φ ψ : P ⟶ P'}
    (hφψ : BunParabolic.forget.map φ = BunParabolic.forget.map ψ) : φ = ψ := by
  have hbundle : BunParabolic.Hom.bundle φ = BunParabolic.Hom.bundle ψ := hφψ
  refine BunParabolic.Hom.ext hbundle (funext fun k ↦ ?_)
  have := hmono k
  refine (cancel_mono (P'.parabolic k).map).1 ?_
  rw [← BunParabolic.Hom.map_comm φ, ← BunParabolic.Hom.map_comm ψ, hbundle]

end Parabolic

section Shatz

variable {X : Scheme.{u}} {R : CommRingCat.{u}} {q : X ⟶ Spec R}
variable {𝒢 P L : Over X} [GrpObj 𝒢] [GrpObj P] [GrpObj L]
variable {D : Bun.StabilityDatum q 𝒢} {i : P ⟶ 𝒢} {DL : Bun.StabilityDatum q L}

/-- For `P = 𝒢` every functional on the characters is strictly dominant.
Catalogue: rt-def-harder-narasimhan-stratum. -/
theorem isStrictlyDominant_of_isIso [IsIso i] (d) : ComplementaryLemmas.IsStrictlyDominant D i d := by
  refine ⟨Or.inl inferInstance, fun j e _ h ↦ ?_⟩
  have hj : IsIso (D.incl j) := ((Iso.eq_inv_comp e).2 h) ▸ inferInstance
  exact absurd hj (D.not_isIso_incl j)

/-- A strictly dominant functional is positive on `2ρ_P`, for a parabolic `P` of the datum.
Catalogue: rt-def-harder-narasimhan-stratum. -/
theorem twoRho_pos_of_isStrictlyDominant {j : D.Idx} {d}
    (h : ComplementaryLemmas.IsStrictlyDominant D (D.incl j) d) : 0 < d ⟨D.twoRho j, inferInstance⟩ := by
  have hj := h.2 j (Iso.refl _) (inferInstanceAs (IsMonHom (𝟙 _))) (Category.id_comp _)
  simpa only [Iso.refl_hom, Category.id_comp] using hj.1

/-- For `P = L = 𝔾_m,X` and `π = 𝟙`, a geometric point `a` of `Shatz^d` has degree `d(𝟙)`: the
identity induction along `χ = 𝟙` has `a` as its induced line bundle.
Catalogue: rt-def-harder-narasimhan-stratum. -/
theorem deg_eq_of_mem_shatzStratum_gm
    {D DL : Bun.StabilityDatum q (Over.mk (pullback.snd (torusScheme R ℤ ↘ Spec R) q))} {i d}
    {a : Bun q (Over.mk (pullback.snd (torusScheme R ℤ ↘ Spec R) q))}
    (ha : Bun.shatzStratum D i DL (𝟙 _) d a) (hg : a.base.left.IsGeometricPoint) :
    DL.deg a = d ⟨𝟙 _, inferInstance⟩ := by
  have hdeg := (ha.2 a (𝟙 a) hg).1
  exact hdeg ⟨𝟙 _, inferInstance⟩
    ⟨a.base, a.torsor, a.torsor, 𝟙 _, Category.id_comp _, by simp⟩ ⟨Iso.refl _⟩

/-- Exclusion: for `P = L = 𝔾_m,X` and `π = 𝟙`, a line bundle on a geometric fibre with a section
(degree `0`) lies in no stratum `Shatz^d` with `d(𝟙) ≠ 0`.
Catalogue: rt-def-harder-narasimhan-stratum. -/
theorem not_mem_shatzStratum_of_section
    {D DL : Bun.StabilityDatum q (Over.mk (pullback.snd (torusScheme R ℤ ↘ Spec R) q))} {i d}
    (hd : d ⟨𝟙 _, inferInstance⟩ ≠ 0)
    {a : Bun q (Over.mk (pullback.snd (torusScheme R ℤ ↘ Spec R) q))}
    (hg : a.base.left.IsGeometricPoint) (s : (Over.pullback q).obj a.base ⟶ a.torsor.tot)
    (hs : s ≫ a.torsor.proj = 𝟙 _) : ¬ Bun.shatzStratum D i DL (𝟙 _) d a := by
  intro hmem
  have hzero := DL.deg_eq_zero_of_section a hg s hs
  exact hd ((deg_eq_of_mem_shatzStratum_gm hmem hg).symm.trans hzero)

/-- The strata are disjoint in `d`: at a geometric point carrying an induction along `χ`, two
strata containing it have `d(χ) = d'(χ)`.
Catalogue: rt-def-harder-narasimhan-stratum. -/
theorem shatzStratum_disjoint {π : P ⟶ L} [IsMonHom π]
    (χ : P ⟶ Over.mk (pullback.snd (torusScheme R ℤ ↘ Spec R) q)) [IsMonHom χ] {d d'}
    (l : Bun.Induction q χ) (hg : l.base.left.IsGeometricPoint)
    (h : Bun.shatzStratum D i DL π d ⟨l.base, l.torsor⟩)
    (h' : Bun.shatzStratum D i DL π d' ⟨l.base, l.torsor⟩) :
    d ⟨χ, inferInstance⟩ = d' ⟨χ, inferInstance⟩ := by
  have e₁ := (h.2 _ (𝟙 _) hg).1 ⟨χ, inferInstance⟩ l ⟨Iso.refl _⟩
  have e₂ := (h'.2 _ (𝟙 _) hg).1 ⟨χ, inferInstance⟩ l ⟨Iso.refl _⟩
  exact e₁.symm.trans e₂

/-- For `P = L` (`π = 𝟙`), every geometric point of `Shatz^d_L` is semistable.
Catalogue: rt-def-harder-narasimhan-stratum. -/
theorem isSemistable_of_mem_shatzStratum_id {i : L ⟶ 𝒢} {d} {a : Bun q L}
    (ha : Bun.shatzStratum D i DL (𝟙 L) d a) {b : Bun q L} (f : b ⟶ a)
    (hb : b.base.left.IsGeometricPoint) : DL.IsSemistable b := by
  have hss := (ha.2 b f hb).2
  exact hss ⟨b.base, b.torsor, b.torsor, 𝟙 _, Category.id_comp _, by simp⟩ ⟨Iso.refl _⟩

/-- `Shatz^d_P` is a substack: it is stable under pullback along morphisms of `Bun_P`.
Catalogue: rt-def-harder-narasimhan-stratum. -/
theorem shatzStratum_of_hom {π : P ⟶ L} [IsMonHom π] {d} {a b : Bun q P} (f : b ⟶ a)
    (ha : Bun.shatzStratum D i DL π d a) : Bun.shatzStratum D i DL π d b :=
  ⟨ha.1, fun b' f' ↦ ha.2 b' (f' ≫ f)⟩

/-- The strata of proper parabolics lie in the unstable locus: the `𝒢`-bundle induced from a point
of `Shatz^d_P` over a geometric point is not semistable.
Catalogue: rt-def-harder-narasimhan-stratum. -/
theorem not_isSemistable_of_mem_shatzStratum (hD : D.deg = DL.deg) {j : D.Idx}
    {π : D.parabolic j ⟶ L} [IsMonHom π] {d} (r : Bun.Induction q (D.incl j))
    (hr : r.base.left.IsGeometricPoint) (l : Bun.Induction q (D.twoRho j))
    (e : (⟨l.base, l.torsor⟩ : Bun q (D.parabolic j)) ≅ ⟨r.base, r.torsor⟩)
    (h : Bun.shatzStratum D (D.incl j) DL π d ⟨r.base, r.torsor⟩) :
    ¬ D.IsSemistable ⟨r.base, r.induced⟩ := by
  intro hs
  refine hs _ (𝟙 _) hr ⟨j, r, l, ⟨Iso.refl _⟩, ⟨e⟩, ?_⟩
  rw [hD, (h.2 _ (𝟙 _) hr).1 ⟨D.twoRho j, inferInstance⟩ l ⟨e⟩]
  exact twoRho_pos_of_isStrictlyDominant h.1

/-- A `P`-bundle with a section over a geometric point, for a proper parabolic `P`, lies in no
stratum: its degrees are `0`.
Catalogue: rt-def-harder-narasimhan-stratum. -/
theorem not_mem_shatzStratum_of_trivial {j : D.Idx} {π : D.parabolic j ⟶ L} [IsMonHom π]
    (l : Bun.Induction q (D.twoRho j)) (hl : l.base.left.IsGeometricPoint)
    (s : (Over.pullback q).obj l.base ⟶ l.torsor.tot) (hs : s ≫ l.torsor.proj = 𝟙 _) (d) :
    ¬ Bun.shatzStratum D (D.incl j) DL π d ⟨l.base, l.torsor⟩ := by
  intro h
  have hdeg := (h.2 _ (𝟙 _) hl).1 ⟨D.twoRho j, inferInstance⟩ l ⟨Iso.refl _⟩
  refine (twoRho_pos_of_isStrictlyDominant h.1).ne' (hdeg.symm.trans ?_)
  exact DL.deg_eq_zero_of_section _ hl (s ≫ l.map) (by rw [Category.assoc, l.map_proj, hs])

end Shatz

section Laumon

open Laumon

variable {Z B : Scheme.{u}} {f : Z ⟶ B}
variable {W : Over B} {A : ℕ → Z.Modules}

/-- `s_{n} : Ω^n → F_1` is an isomorphism. -/
instance isIso_bottom {k : ℕ} (E : OmegaFlag f W A (k + 1)) : IsIso E.bottom := by
  have hπ := cokernel.π_of_zero (E.bot.eq_of_src (E.incl 0) 0)
  unfold OmegaFlag.bottom
  infer_instance

/-- `ν̃` lands in embeddings: `s ∘ s_n : Ω^n → L` is a monomorphism.
Catalogue: rt-con-representable-morphism-q-m-n. -/
theorem mono_nuTilde_hom {k : ℕ} (c : LaumonQ f W A (k + 1)) :
    Mono (LaumonQ.nuTilde.obj c).hom := by
  have hincl : ∀ i : ℕ, Mono (c.flag.inclFromOne i) := by
    intro i
    induction i with
    | zero =>
      simp only [Flag.inclFromOne]
      infer_instance
    | succ l ih =>
      have hl := c.flag.mono (l + 1)
      simp only [Flag.inclFromOne]
      infer_instance
  have hk := hincl k
  have hemb := c.emb_mono
  change Mono (c.flag.bottom ≫ c.flag.inclFromOne k ≫ c.emb)
  infer_instance

/-- `ν̃` remembers `L` and `s`: its section factors through `s : J ↪ L`.
Catalogue: rt-con-representable-morphism-q-m-n. -/
theorem nuTilde_hom_factors {k : ℕ} (c : LaumonQ f W A (k + 1)) :
    ∃ g, (LaumonQ.nuTilde.obj c).hom = g ≫ c.emb := by
  refine ⟨c.flag.bottom ≫ c.flag.inclFromOne k, ?_⟩
  simp [LaumonQ.nuTilde]

/-- In rank one, `ν̃(q) = {L, s ∘ s_0}` with `s_0 : Ω^0 ≅ J` an isomorphism.
Catalogue: rt-con-representable-morphism-q-m-n. -/
theorem nuTilde_hom_rank_one (c : LaumonQ f W A (0 + 1)) :
    ∃ e : family.const f W (A 0) ≅ c.flag.step 1, (LaumonQ.nuTilde.obj c).hom = e.hom ≫ c.emb := by
  refine ⟨asIso c.flag.bottom, ?_⟩
  simp [LaumonQ.nuTilde, Flag.inclFromOne]

/-- `ν̃` detects `Q̃^0` in rank one: `ν̃(q) = {L, s ∘ s_0}` is an isomorphism `Ω^0 ⊠ O_T ≅ L`
exactly when `s : J → L` is (`s_0` is an isomorphism).
Catalogue: rt-con-representable-morphism-q-m-n. -/
theorem isIso_nuTilde_hom_iff (c : LaumonQ f W A (0 + 1)) :
    IsIso (LaumonQ.nuTilde.obj c).hom ↔ IsIso c.emb := by
  obtain ⟨e, he⟩ := nuTilde_hom_rank_one c
  rw [he]
  exact isIso_comp_left_iff _ _

/-- The restrictions `J_i → F_i` of `s` in the graph of `r` are injective.
Catalogue: rt-con-map-sets-r-q-q. -/
theorem mono_saturation_map {k : ℕ} {c : LaumonQ f W A k} (τ : c.Saturation) (i : ℕ)
    (hi : i ≤ k) : Mono (τ.map i) := by
  have hemb := c.emb_mono
  -- descending induction on the index, phrased through its distance `d` to the top
  have key : ∀ d l, l + d = k → Mono (τ.map l) := by
    intro d
    induction d with
    | zero =>
      intro l hl
      obtain rfl : l = k := by omega
      exact mono_of_mono_fac τ.map_top
    | succ d ih =>
      intro l hl
      have hnext := ih (l + 1) (by omega)
      have hflag := c.flag.mono l
      exact mono_of_mono_fac (τ.map_comm l).symm
  exact key (k - i) i (by omega)

/-- The inclusion `F_j ⊂ F_{j+k}` of a flag. -/
def inclUp {l : ℕ} (E : Flag f W l) (i : ℕ) :
    (d : ℕ) → (E.step i ⟶ E.step (i + d))
  | 0 => 𝟙 _
  | d + 1 => inclUp E i d ≫ E.incl (i + d)

/-- The maps `J_i → F_i` of the graph of `r` commute with the inclusions `J_j ⊂ J_{j+k}`
and `F_j ⊂ F_{j+k}`. -/
theorem saturation_map_comp_inclUp {k : ℕ} {c : LaumonQ f W A k} (τ : c.Saturation) (i d : ℕ) :
    τ.map i ≫ inclUp τ.target.flag i d = inclUp c.flag.toFlag i d ≫ τ.map (i + d) := by
  induction d with
  | zero =>
    change τ.map i ≫ 𝟙 _ = 𝟙 _ ≫ τ.map i
    rw [Category.comp_id, Category.id_comp]
  | succ l ih =>
    change τ.map i ≫ inclUp _ i l ≫ _ = (inclUp _ i l ≫ _) ≫ _
    rw [reassoc_of% ih, ← τ.map_comm, Category.assoc]
    rfl

/-- The restriction law of `r`: for every `j ≤ n` (`n = j + k`), `J_j → F_j` followed by
`F_j ⊂ F_n ≅ L` is `J_j ⊂ J_n` followed by `s : J ↪ L`.
Catalogue: rt-con-map-sets-r-q-q. -/
theorem saturation_restrict (i d : ℕ) {c : LaumonQ f W A (i + d)} (τ : c.Saturation) :
    τ.map i ≫ inclUp τ.target.flag i d ≫ τ.top.hom = inclUp c.flag.toFlag i d ≫ c.emb := by
  rw [reassoc_of% (saturation_map_comp_inclUp τ i d), τ.map_top]

/-- Degenerate case: on the locus `Q̃^0` where `s : J → L` is an isomorphism, `J → F_n` is an
isomorphism (`r` does not saturate anything).
Catalogue: rt-con-map-sets-r-q-q. -/
theorem isIso_saturation_map_of_isIso_emb {k : ℕ} {c : LaumonQ f W A k} [IsIso c.emb]
    (τ : c.Saturation) : IsIso (τ.map k) := by
  have htop : τ.map k = c.emb ≫ τ.top.inv := (Iso.eq_comp_inv _).mpr τ.map_top
  rw [htop]
  infer_instance

end Laumon

section Models


open scoped MonObj
open CartesianMonoidalCategory
open RT.Witnesses.AlgebraicGeometry.Stack.BunG.Stability (Bor GL2 dB det borC borHom gl2C
  gl2Hom inclC liftBor ringQ curve origin origin_curve)

section Generic

variable {E : Type*} [Category E] [CartesianMonoidalCategory E]
variable {A B Z Z' : E} [GrpObj A] [GrpObj B] (j : A ⟶ B) [IsMonHom j]

attribute [local instance] ParabolicSanity.leftModObj in
/-- `i × f : G × Y → H × Y'` is equivariant along a homomorphism `i`. -/
theorem smul_tensorHom (h : Z ⟶ Z') :
    ModObj.smul (M := A) (X := A ⊗ Z) ≫ (j ⊗ₘ h) =
      (j ⊗ₘ (j ⊗ₘ h)) ≫ ModObj.smul (M := B) (X := B ⊗ Z') := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [left_smul, MonObj.mul_eq_mul, MonObj.comp_mul, MonObj.mul_comp]

/-- `i × f` intertwines right multiplication by `f^* u` and by `i ∘ u`. -/
theorem tensorHom_rightMul (h : Z ⟶ Z') (v : Z' ⟶ A) :
    (j ⊗ₘ h) ≫ rightMul (v ≫ j) = rightMul (h ≫ v) ≫ (j ⊗ₘ h) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [rightMul, MonObj.comp_mul, MonObj.mul_comp]

end Generic

instance : Algebra.FinitePresentation ℚ (GL2 ℚ) := by
  have hloc : Algebra.FinitePresentation (MvPolynomial (Fin 2 × Fin 2) ℚ) (GL2 ℚ) := by
    exact IsLocalization.Away.finitePresentation (det ℚ)
  exact Algebra.FinitePresentation.trans ℚ (MvPolynomial (Fin 2 × Fin 2) ℚ) (GL2 ℚ)

instance : Algebra.FinitePresentation ℚ (Bor ℚ) := by
  have hloc : Algebra.FinitePresentation (MvPolynomial (Fin 3) ℚ) (Bor ℚ) := by
    exact IsLocalization.Away.finitePresentation (dB ℚ)
  exact Algebra.FinitePresentation.trans ℚ (MvPolynomial (Fin 3) ℚ) (Bor ℚ)

instance : Flat gl2Hom :=
  HasRingHomProperty.Spec_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)

instance : LocallyOfFinitePresentation gl2Hom := by
  exact HasRingHomProperty.Spec_iff.2 (RingHom.finitePresentation_algebraMap.2 inferInstance)

instance : Flat borHom :=
  HasRingHomProperty.Spec_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)

instance : LocallyOfFinitePresentation borHom := by
  exact HasRingHomProperty.Spec_iff.2 (RingHom.finitePresentation_algebraMap.2 inferInstance)

instance : Flat gl2C.hom := by
  dsimp
  infer_instance

instance : LocallyOfFinitePresentation gl2C.hom := by
  dsimp
  infer_instance

instance : Flat borC.hom := by
  dsimp
  infer_instance

instance : LocallyOfFinitePresentation borC.hom := by
  dsimp
  infer_instance

/-- The test scheme `T = Spec ℚ`. -/
abbrev baseQ : Over (Spec ringQ) :=
  Over.mk (𝟙 _)

/-- `X_T = 𝔸¹_ℚ`. -/
abbrev curveQ : Over (Spec (.of (Polynomial ℚ))) :=
  (Over.pullback curve).obj baseQ

/-- The point `0` of `𝔸¹` in the family over `T`, `T → X` through `y`. -/
abbrev pointQ : Over (Spec (.of (Polynomial ℚ))) :=
  Over.mk (baseQ.hom ≫ origin)

/-- `y_T : T → X_T` for `y = 0`. -/
abbrev zeroSec : pointQ ⟶ curveQ :=
  Bun.fibreSection origin origin_curve baseQ

/-- The trivial `GL₂`-bundle `GL₂ × 𝔸¹_ℚ` over `T = Spec ℚ`. -/
def gl2TrivialBun : Bun curve gl2C where
  base := baseQ
  torsor := trivialTorsor gl2C curveQ

attribute [local instance] ParabolicSanity.leftModObj in
/-- The standard flag at `y = 0` as a parabolic structure: on the trivial `GL₂`-bundle over
`𝔸¹_ℚ` (`T = Spec ℚ`), the reduction of the fibre `P_0 = GL₂` to the upper triangular Borel `B`
is the trivial `B`-torsor `E = B × {0}` with `E → P`, `(b, 0) ↦ (b, 0)`, equivariant along
`B ↪ GL₂` (the `T`-point `B ∈ GL₂/B = ℙ¹`, the line `ℚ e₁`). -/
def borelReductionAtZero :
    Bun.ParabolicStructure inclC origin origin_curve gl2TrivialBun :=
  { torsor := trivialTorsor borC pointQ, map := inclC ⊗ₘ zeroSec,
    map_proj := tensorHom_snd _ _, smul_map := smul_tensorHom inclC zeroSec }

/-- The unipotent point `u = (1 1; 0 1)` of `B(ℚ)`, `ℚ[B] → ℚ`. -/
def evalU :
    CommRingCat.of (Bor ℚ) ⟶ ringQ :=
  CommRingCat.ofHom
    (liftBor (k := ℚ) ![1, 1, 1] (by simp)).toRingHom

/-- `u` is a `ℚ`-point of `B`. -/
theorem evalU_section :
    Spec.map evalU ≫ borHom = 𝟙 _ := by
  refine (Spec.map_comp (CommRingCat.ofHom (algebraMap ℚ (Bor ℚ))) evalU).symm.trans ?_
  rw [← Spec.map_id]
  congr 1
  ext t
  exact congrFun (congrArg DFunLike.coe (RingHom.ext_rat _ (RingHom.id ℚ))) t

/-- The constant section `u` of `B × 𝔸¹ → 𝔸¹` over an `𝔸¹`-scheme `W`. -/
def constU (V : Over (Spec (.of (Polynomial ℚ)))) : V ⟶ borC :=
  Over.homMk
    (pullback.lift (V.hom ≫ curve ≫ Spec.map evalU) V.hom (by
      rw [Category.assoc, Category.assoc]
      rw [evalU_section, Category.comp_id]))
    (pullback.lift_snd _ _ _)

/-- The constant section `u` is natural in `W`. -/
theorem comp_constU {V V' : Over (Spec (.of (Polynomial ℚ)))} (h : V ⟶ V') :
    h ≫ constU V' = constU V := by
  ext
  simp only [constU, Over.homMk_left, Over.comp_left]
  apply pullback.hom_ext
  · -- the component in `B`
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc, Over.w h]
  · -- the component in `𝔸¹`
    rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Over.w h]

/-- A point of `Bun_{GL₂,(y)}` on `𝔸¹_ℚ` with one marked point `y = 0` and `B ⊂ GL₂` upper
triangular: the trivial `GL₂`-bundle with the standard flag `borelReductionAtZero` at `0`. -/
def bunParabolicBorel :
    BunParabolic inclC (fun _ : Unit ↦ origin) (fun _ ↦ origin_curve) :=
  ⟨gl2TrivialBun, fun _ ↦ borelReductionAtZero⟩

attribute [local instance] ParabolicSanity.leftModObj in
/-- Right multiplication by `u ∈ B(ℚ) ⊂ GL₂(ℚ)` on the trivial `GL₂`-bundle, over `𝟙 T`. -/
def unipotentBun :
    gl2TrivialBun ⟶ gl2TrivialBun where
  base := 𝟙 _
  tot := rightMul <| constU curveQ ≫ inclC
  isModHom :=
    inferInstanceAs (IsModHom gl2C <| rightMul <| constU curveQ ≫ inclC)
  isPullback := by
    rw [CategoryTheory.Functor.map_id]
    have hiso : ∀ v : curveQ ⟶ gl2C, IsIso (rightMul v) := fun v ↦
      ⟨rightMul v⁻¹, rightMul_comp_inv v, by simpa using rightMul_comp_inv v⁻¹⟩
    have hu : IsIso (rightMul (constU curveQ ≫ inclC)) := hiso _
    exact @IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ hu _
      ⟨by simp [rightMul, gl2TrivialBun, trivialTorsor]⟩

attribute [local instance] ParabolicSanity.leftModObj in
/-- An automorphism of the point `bunParabolicBorel` of `Bun_{GL₂,(y)}`: right multiplication by
the unipotent `u = (1 1; 0 1) ∈ B(ℚ)` on the trivial `GL₂`-bundle and on its reduction `B × {0}`
at `0`, `(b, 0) ↦ (b u, 0)`. Its component on the reduction is not the identity (`u ≠ 1`), and
`u` is not central in `GL₂`; it commutes with the reduction map because `B ↪ GL₂` is a
homomorphism. -/
def bunParabolicUnipotent :
    BunParabolic.Hom bunParabolicBorel bunParabolicBorel where
  bundle := unipotentBun
  parabolic := fun _ ↦ rightMul (constU pointQ)
  isModHom := fun _ ↦
    inferInstanceAs (IsModHom borC <| rightMul <| constU pointQ)
  map_comm := fun _ ↦ by
    have hcomm := tensorHom_rightMul inclC zeroSec (constU curveQ)
    rw [comp_constU zeroSec] at hcomm
    exact hcomm

end Models

section LaumonModels

open Laumon ZeroObject
open RT.Witnesses.AlgebraicGeometry.Stack.BunG.Stability (curve origin origin_curve ringQ)

/-- The coordinate ring `ℚ[x]` of the affine line. -/
abbrev ringA1 : CommRingCat.{0} :=
  .of (Polynomial ℚ)

/-- Evaluation at `x = 0`, `ℚ[x] → ℚ` (`origin` is its `Spec`). -/
abbrev evalZero : ringA1 ⟶ ringQ :=
  CommRingCat.ofHom (Polynomial.evalRingHom 0)

/-- `O_Y` as an `O_Y`-module. -/
abbrev unitM (Z : Scheme.{u}) : Z.Modules :=
  SheafOfModules.unit Z.ringCatSheaf

/-- `O ≅ O^1`. -/
def unitIsoFree (Z : Scheme.{u}) :
    unitM Z ≅ SheafOfModules.free (ULift.{u} (Fin 1)) :=
  ⟨(coproductUniqueIso fun _ : ULift.{u} (Fin 1) ↦ SheafOfModules.unit Z.ringCatSheaf).inv,
    (coproductUniqueIso fun _ : ULift.{u} (Fin 1) ↦ SheafOfModules.unit Z.ringCatSheaf).hom,
    (coproductUniqueIso _).inv_hom_id, (coproductUniqueIso _).hom_inv_id⟩

/-- `O_Y` is a line bundle. -/
theorem unitM_rank (Z : Scheme.{u}) :
    IsLocallyFreeWithRank (fun _ ↦ 1) (unitM Z) :=
  fun z ↦ ⟨_, 𝟙 _, inferInstance, ⟨z, rfl⟩, ⟨Scheme.Modules.restrictUnitIso _ ≪≫ unitIsoFree _⟩⟩

variable {Y : Scheme.{u}}

/-- `IsLocallyFreeWithRank r` is invariant under isomorphism. -/
theorem isLocallyFreeWithRank_of_iso {r : Y → ℕ} {M N : Y.Modules}
    (e : M ≅ N) (hM : IsLocallyFreeWithRank r M) : IsLocallyFreeWithRank r N := by
  intro z
  obtain ⟨U, j, hj, hz, ⟨φ⟩⟩ := hM z
  exact ⟨U, j, hj, hz, ⟨(Scheme.Modules.restrictFunctor j).mapIso e.symm ≪≫ φ⟩⟩

/-- A free sheaf of finite rank is finitely presented. -/
theorem isFinitePresentation_free (β : Type u) [Finite β] :
    SheafOfModules.IsFinitePresentation.{u, u, u}
      (R := Y.ringCatSheaf) (SheafOfModules.free β) := by
  -- generators indexed by `β`, and no relations
  let pres : (SheafOfModules.free (R := Y.ringCatSheaf) β).Presentation :=
    SheafOfModules.presentationOfIsCokernelFree
      (ι := PEmpty) 0 (𝟙 _) (by rw [Category.comp_id])
      (CokernelCofork.IsColimit.ofId _ rfl)
  constructor
  refine ⟨pres.quasicoherentData, ?_⟩
  constructor
  intro _
  constructor
  · constructor
    exact inferInstanceAs (Finite β)
  · constructor
    change Finite PEmpty
    infer_instance

/-- The free sheaf of modules on the empty type is zero. -/
theorem isZero_free_empty :
    IsZero (SheafOfModules.free
      (R := Y.ringCatSheaf) (ULift.{u} (Fin 0))) := by
  rw [IsZero.iff_id_eq_zero]
  refine Sigma.hom_ext _ _ fun k ↦ ?_
  exact k.down.elim0

/-- The zero sheaf is a torsion family of length `0`. -/
theorem isTorsionFamily_of_isZero {C B : Scheme.{u}}
    {q : C ⟶ B} {W : Over B} {F : (family q W).Modules}
    (h0 : IsZero F) :
    IsTorsionFamily q W (fun _ ↦ 0) F := by
  refine ⟨?_, ?_, ?_⟩
  · exact (SheafOfModules.isFinitePresentation.{u, u, u} _).prop_of_iso
      ((isZero_free_empty (Y := family q W)).iso h0) (isFinitePresentation_free _)
  · exact ⟨∅, Scheme.emptyTo _, 0, inferInstance, inferInstance,
      ⟨(Functor.map_isZero _ (isZero_zero _)).iso h0⟩⟩
  · refine fun z ↦ ⟨_, 𝟙 _, inferInstance, ⟨z, rfl⟩, ⟨IsZero.iso ?_ isZero_free_empty⟩⟩
    exact Functor.map_isZero _ (Functor.map_isZero _ h0)

/-- `O_{X_T} ≅ O_X ⊠ O_T` when `T → S` is an open immersion. -/
def constUnitIso {C B : Scheme.{u}} (q : C ⟶ B)
    (W : Over B) [IsOpenImmersion W.hom] :
    unitM (family q W) ≅ family.const q W (unitM C) :=
  (Scheme.Modules.restrictUnitIso _).symm ≪≫ (Scheme.Modules.restrictFunctorIsoPullback
    (pullback.fst q W.hom)).app _

instance :
    IsOpenImmersion baseQ.hom :=
  inferInstanceAs (IsOpenImmersion (𝟙 (Spec ringQ)))

/-- `X_T = 𝔸¹_ℚ ×_{Spec ℚ} Spec ℚ`. -/
abbrev XT :
    Scheme.{0} :=
  family curve baseQ

/-- `Ω^a = O` on `𝔸¹_ℚ` (`Ω_{𝔸¹} = O dt`). -/
abbrev omegaA1 :
    ℕ → (Spec ringA1).Modules :=
  fun _ ↦ unitM _

/-- The steps `F_0 = 0`, `F_j = O` (`j ≥ 1`) of the flag `0 ⊂ O`. -/
def lineStep : ℕ → XT.Modules
  | 0 => 0
  | _ + 1 => unitM XT

/-- The inclusions of the flag `0 ⊂ O = O = ⋯`. -/
def lineIncl :
    ∀ k : ℕ, lineStep k ⟶ lineStep (k + 1)
  | 0 => 0
  | _ + 1 => 𝟙 (unitM XT)

/-- `F_1 → F_1/F_0` is an isomorphism (`F_0 = 0`). -/
theorem isIso_π_lineIncl :
    IsIso (cokernel.π (lineIncl 0)) :=
  cokernel.π_of_zero rfl

/-- `F_1 ≅ F_1/F_0`. -/
def lineπIso :
    lineStep 1 ≅ cokernel (lineIncl 0) :=
  @asIso _ _ _ _
    (cokernel.π (lineIncl 0)) isIso_π_lineIncl

/-- The full flag `0 ⊂ O` of the trivial line bundle on `X_T`. -/
def lineFlag :
    Flag curve baseQ 1 where
  step := lineStep
  incl := lineIncl
  mono
    | 0 =>
      mono_of_source_iso_zero _ (Iso.refl _)
    | _ + 1 =>
      inferInstanceAs (Mono (𝟙 (unitM XT)))
  bot := isZero_zero _
  stable
    | 0, hk => absurd hk (by omega)
    | _ + 1, _ =>
      inferInstanceAs (IsIso (𝟙 (unitM XT)))

/-- `Ω^0 ⊠ O_T = O ≅ O / 0 = F_1/F_0`. -/
def lineGr :
    family.const curve baseQ (unitM _) ≅
      cokernel (lineIncl 0) :=
  (constUnitIso curve baseQ).symm ≪≫
    lineπIso

/-- The `Ω`-flag `0 ⊂ O` with `s_0 : Ω^0 = O ≅ F_1/F_0`. -/
def lineOmegaFlag :
    OmegaFlag curve baseQ omegaA1 1 where
  toFlag := lineFlag
  gr
    | 0, _ => lineGr
    | _ + 1, hk => absurd hk (by omega)

/-- `0_* O_{Spec ℚ}`, the skyscraper `ℚ` at `0 ∈ 𝔸¹`. -/
abbrev originSheaf :
    (Spec ringA1).Modules :=
  (Scheme.Modules.pushforward (Spec.map evalZero)).obj
    (unitM (Spec ringQ))

/-- The global sections of `0_* O_{Spec ℚ}` as a `ℚ[x]`-module. -/
def originSections :
    ModuleCat ringA1 :=
  (moduleSpecΓFunctor (R := ringA1)).obj originSheaf

/-- The section `1`. -/
def originOne :
    originSections :=
  show Γ(Spec ringQ, ⊤) from
    (Scheme.ΓSpecIso ringQ).inv 1

/-- `0^♯` on global sections is evaluation at `0`. -/
lemma appTop_evalZero (f : Polynomial ℚ) :
    (Spec.map evalZero).appTop ((Scheme.ΓSpecIso ringA1).inv f) =
      (Scheme.ΓSpecIso ringQ).inv (Polynomial.eval 0 f) := by
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

/-- `ℚ[x]` acts on the sections of `0_* O` through `r ↦ r(0)`. -/
lemma smul_originOne (f : Polynomial ℚ) :
    f • originOne = show originSections from
      (Scheme.ΓSpecIso ringQ).inv (Polynomial.eval 0 f) := by
  change (Spec.map evalZero).appTop ((Scheme.ΓSpecIso ringA1).inv f) *
    (Scheme.ΓSpecIso ringQ).inv 1 = _
  rw [appTop_evalZero f, ← map_mul, mul_one]

/-- `ℚ[x]` as a module over itself. -/
abbrev polyModule :
    ModuleCat ringA1 :=
  ModuleCat.of ringA1 (Polynomial ℚ)

/-- Multiplication by `x` on `ℚ[x]`. -/
def xMul :
    polyModule ⟶ polyModule :=
  ModuleCat.ofHom
    (LinearMap.mulLeft ringA1 (Polynomial.X : Polynomial ℚ))

/-- `ℚ[x] → Γ(0_* O)`, `r ↦ r • 1 = r(0)`. -/
def evalπ :
    polyModule ⟶ originSections :=
  (ModuleCat.ofHom (Y := originSections) (LinearMap.toSpanSingleton
    ringA1 originSections originOne) :)

/-- `evalπ` is evaluation at `0`. -/
lemma evalπ_apply (f : Polynomial ℚ) :
    evalπ.hom f = show originSections from
      (Scheme.ΓSpecIso ringQ).inv (Polynomial.eval 0 f) :=
  smul_originOne f

/-- `ℚ[x] --x--> ℚ[x] --ev₀--> ℚ` is exact. -/
lemma exact_xMul :
    Function.Exact xMul.hom evalπ.hom := by
  have hinj : Function.Injective (Scheme.ΓSpecIso ringQ).inv := by
    intro a b hab
    simpa using congrArg (Scheme.ΓSpecIso ringQ).hom hab
  intro f
  rw [evalπ_apply]
  change (Scheme.ΓSpecIso ringQ).inv (Polynomial.eval 0 f) = 0 ↔ _
  rw [map_eq_zero_iff _ hinj,
    ← Polynomial.coeff_zero_eq_eval_zero,
    ← Polynomial.X_dvd_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, hg.symm⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, hg.symm⟩

/-- Evaluation at `0` is surjective. -/
lemma surjective_evalπ :
    Function.Surjective evalπ.hom := by
  intro c
  refine ⟨Polynomial.C ((Scheme.ΓSpecIso ringQ).hom c), ?_⟩
  rw [evalπ_apply,
    Polynomial.eval_C]
  exact (Scheme.ΓSpecIso ringQ).hom_inv_id_apply c

/-- `x ≫ ev₀ = 0`. -/
lemma xMul_evalπ :
    xMul ≫ evalπ = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun f ↦ ?_)
  exact exact_xMul.apply_apply_eq_zero f

/-- `ℚ[x]/x ≅ Γ(0_* O)`, as a cokernel of `x` in `ℚ[x]`-modules. -/
def xCofork :
    IsColimit (CokernelCofork.ofπ evalπ xMul_evalπ) :=
  ModuleCat.isColimitCokernelCofork _ _
    exact_xMul surjective_evalπ

/-- Multiplication by `x` on `O_{𝔸¹} = ℚ[x]~`. -/
abbrev xTilde :
    unitM (Spec ringA1) ⟶ unitM (Spec ringA1) :=
  tilde.map xMul

/-- `tilde` preserves cokernels (generic in the ring). -/
def cokernelTildeIso {A : CommRingCat.{0}} {K L Q : ModuleCat A}
    {a : K ⟶ L} {b : L ⟶ Q} {hab : a ≫ b = 0}
    (hQ : IsColimit (CokernelCofork.ofπ b hab)) :
    cokernel (tilde.map a) ≅ tilde Q :=
  IsColimit.coconePointUniqueUpToIso
    (colimit.isColimit _) (CokernelCofork.mapIsColimit _ hQ (tilde.functor A))

/-- `(Spec φ)_* O` is quasi-coherent (generic in the rings). -/
lemma isIso_fromTildeΓ_pushforward_unit {A B : CommRingCat.{0}} (ψ : A ⟶ B) :
    IsIso ((Scheme.Modules.pushforward (Spec.map ψ)).obj
      (SheafOfModules.unit (Spec B).ringCatSheaf)).fromTildeΓ :=
  isIso_fromTildeΓ_pushforward ψ _

/-- `O_{𝔸¹}/x ≅ 0_* O_{Spec ℚ}`. -/
def cokernelXTildeIso :
    cokernel xTilde ≅ originSheaf :=
  cokernelTildeIso xCofork ≪≫
    @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ
      (R := ringA1) originSheaf) (isIso_fromTildeΓ_pushforward_unit evalZero)

/-- A map of `O`-modules injective on all sections is a monomorphism. -/
lemma mono_of_app_injective {Z : Scheme.{0}} {F G : Z.Modules} (ψ : F ⟶ G)
    (hψ : ∀ U, Function.Injective (ψ.app U)) : Mono ψ := by
  refine ⟨fun a b hab ↦ Scheme.Modules.hom_ext _ _ fun U ↦ ?_⟩
  ext s
  apply hψ U
  have key := congrArg (fun k ↦ (Scheme.Modules.Hom.app k U) s) hab
  simpa using key

/-- Localisation of an injective linear map is injective, pointwise. -/
lemma comapFun_injective {A K L : Type} [CommRing A]
    [AddCommGroup K] [Module A K] [AddCommGroup L] [Module A L]
    (g : K →ₗ[A] L) (hg : Function.Injective g) (x : PrimeSpectrum.Top A) :
    Function.Injective
      (StructureSheaf.Localizations.comapFun (σ := RingHom.id A) g x) := by
  intro v w hvw
  induction v using LocalizedModule.induction_on with | h m s => ?_
  induction w using LocalizedModule.induction_on with | h n t => ?_
  rw [StructureSheaf.Localizations.comapFun_mk,
    StructureSheaf.Localizations.comapFun_mk, LocalizedModule.mk_eq] at hvw
  obtain ⟨c, hc⟩ := hvw
  rw [LocalizedModule.mk_eq]
  refine ⟨⟨c.1, c.2⟩, hg ?_⟩
  change g (c.1 • t.1 • m) = g (c.1 • s.1 • n)
  rw [map_smul, map_smul, map_smul, map_smul]
  exact hc

/-- `x : O → O` is injective on every open of `𝔸¹`. -/
lemma injective_xTilde_app (W) :
    Function.Injective (xTilde.app W) := by
  intro s t hst
  apply Subtype.ext
  funext x
  have hx := congrFun (congrArg Subtype.val hst) x
  change
    StructureSheaf.Localizations.comapFun _ _ _ = StructureSheaf.Localizations.comapFun _ _ _ at hx
  exact comapFun_injective _ (fun a b h ↦ mul_left_cancel₀ Polynomial.X_ne_zero h) _ hx

/-- `X_T = 𝔸¹ ×_ℚ Spec ℚ ≅ 𝔸¹`. -/
abbrev curveIso :
    XT ⟶ Spec ringA1 :=
  pullback.fst curve baseQ.hom

instance :
    IsIso baseQ.hom :=
  inferInstanceAs (IsIso (𝟙 _))

instance :
    IsIso curveIso :=
  inferInstance

instance :
    IsOpenImmersion curveIso :=
  inferInstance

/-- `s = x : O_{X_T} → O_{X_T}`, multiplication by the coordinate. -/
def xEmb :
    unitM XT ⟶ unitM XT :=
  (Scheme.Modules.restrictUnitIso curveIso).inv ≫ (Scheme.Modules.restrictFunctor
    curveIso).map xTilde ≫ (Scheme.Modules.restrictUnitIso curveIso).hom

instance :
    Mono xTilde :=
  mono_of_app_injective _ injective_xTilde_app

instance :
    Mono ((Scheme.Modules.restrictFunctor curveIso).map xTilde) :=
  mono_of_app_injective _ fun W ↦ injective_xTilde_app (curveIso ''ᵁ W)

instance : Mono xEmb := by
  unfold xEmb
  infer_instance

/-- The point `0 : T → X_T`. -/
def originPoint :
    Spec ringQ ⟶ XT :=
  pullback.lift origin (𝟙 _) (by simp [origin_curve])

/-- `0 : T → X_T → 𝔸¹` is `y = 0`. -/
lemma originPoint_curveIso :
    originPoint ≫ curveIso = origin :=
  pullback.lift_fst _ _ _

/-- `0 : T → X_T` is a section of `X_T → T`. -/
lemma originPoint_snd :
    originPoint ≫ pullback.snd curve baseQ.hom = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- `L/s(J) = O/x ≅ 0_* O_T` on `X_T`. -/
def cokernelXEmbIso : cokernel xEmb ≅
    (Scheme.Modules.pushforward originPoint).obj (unitM (Spec ringQ)) :=
  cokernel.mapIso xEmb
      ((Scheme.Modules.restrictFunctor curveIso).map xTilde)
      (Scheme.Modules.restrictUnitIso curveIso).symm
      (Scheme.Modules.restrictUnitIso curveIso).symm (by simp [xEmb]) ≪≫
    (PreservesCokernel.iso
      (Scheme.Modules.restrictFunctor curveIso) xTilde).symm ≪≫
    (Scheme.Modules.restrictFunctor curveIso).mapIso
      (cokernelXTildeIso ≪≫ (Scheme.Modules.pushforwardCongr
          originPoint_curveIso.symm).app _ ≪≫
        ((Scheme.Modules.pushforwardComp
          originPoint curveIso).app _).symm) ≪≫
    (Scheme.Modules.restrictFunctorAdjCounitIso
      curveIso).app _

instance :
    IsClosedImmersion originPoint := by
  have hclosed : IsClosedImmersion origin :=
    IsClosedImmersion.spec_of_surjective _ fun c ↦ ⟨Polynomial.C c, Polynomial.eval_C⟩
  have hfac : originPoint = origin ≫ inv curveIso :=
    (IsIso.eq_comp_inv curveIso).mpr originPoint_curveIso
  rw [hfac]
  infer_instance

instance :
    IsFinite (originPoint ≫ pullback.snd curve baseQ.hom) := by
  rw [originPoint_snd]
  infer_instance

/-- `pr_{T*}(O/x) ≅ O_T`. -/
def pushCokernelXEmb :
    unitM (Spec ringQ) ≅ (Scheme.Modules.pushforward
      (pullback.snd curve baseQ.hom)).obj (cokernel xEmb) :=
  ((Scheme.Modules.pushforwardId _).app _).symm ≪≫ (Scheme.Modules.pushforwardCongr
      originPoint_snd.symm).app _ ≪≫
    ((Scheme.Modules.pushforwardComp originPoint
      (pullback.snd curve baseQ.hom)).app (unitM (Spec ringQ))).symm ≪≫
    (Scheme.Modules.pushforward
      (pullback.snd curve baseQ.hom)).mapIso cokernelXEmbIso.symm

/-- Conjugation cancels. -/
lemma conj_comp_inv {D : Type*} [Category D] {P Q : D} (e : P ≅ Q) (k : P ⟶ P) :
    (e.inv ≫ k ≫ e.hom) ≫ e.inv = e.inv ≫ k := by
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- `π ≫ π⁻¹` cancels. -/
lemma comp_inv_cancel {D : Type*} [Category D] {P Q R W : D} (a : P ⟶ Q) (q : Q ⟶ R)
    (hq : IsIso q) (k : Q ⟶ W) : (a ≫ q) ≫ inv q ≫ k = a ≫ k := by
  rw [Category.assoc, IsIso.hom_inv_id_assoc]

/-- Iso, mono, iso compose to a mono. -/
lemma mono_comp_three {D : Type*} [Category D] {P Q R : D} (a : P ⟶ Q) (k : Q ⟶ Q)
    (q : Q ⟶ R) (ha : IsIso a) (hk : Mono k) (hq : IsIso q) : Mono (a ≫ k ≫ q) := by
  infer_instance

/-- `O/x` is finitely presented (the cokernel of `x : O^1 → O^1`). -/
theorem isFinitePresentation_cokernel_xEmb :
    SheafOfModules.IsFinitePresentation.{0, 0, 0}
      (R := XT.ringCatSheaf) (cokernel xEmb) := by
  let e := unitIsoFree XT
  let m := e.inv ≫ xEmb ≫ e.hom
  let pres := SheafOfModules.presentationOfIsCokernelFree m (cokernel.π m) (cokernel.condition m)
    (cokernelIsCokernel m)
  have hm : SheafOfModules.IsFinitePresentation.{0, 0, 0} (cokernel m) := by
    constructor
    refine ⟨pres.quasicoherentData, ?_⟩
    constructor
    intro i
    constructor <;> constructor <;> exact inferInstanceAs (Finite (ULift.{0} (Fin 1)))
  exact (SheafOfModules.isFinitePresentation.{0, 0, 0} _).prop_of_iso (cokernel.mapIso
    m xEmb e.symm e.symm (conj_comp_inv e xEmb)) hm

/-- `L/s(J) = O/x` is a torsion family of length one over `T`: supported on the closed point
`0 : T → X_T`, finite over `T`, with `pr_{T*}(O/x) ≅ O_T`. -/
theorem isTorsionFamily_cokernel_xEmb : IsTorsionFamily curve baseQ
    (fun _ ↦ 1) (cokernel xEmb) := by
  refine ⟨isFinitePresentation_cokernel_xEmb, ?_, ?_⟩
  · exact ⟨Spec ringQ, originPoint, unitM _, inferInstance, inferInstance,
      ⟨cokernelXEmbIso.symm⟩⟩
  · exact isLocallyFreeWithRank_of_iso pushCokernelXEmb (unitM_rank _)

/-- Torsion families are closed under isomorphism. -/
theorem isTorsionFamily_of_iso' {C B : Scheme.{0}}
    {q : C ⟶ B} {W : Over B} {d : W.left → ℕ}
    {F G : (family q W).Modules} (i : F ≅ G)
    (hF : IsTorsionFamily q W d F) :
    IsTorsionFamily q W d G := by
  obtain ⟨hfp, ⟨Z, j, N, hj, hfin, ⟨eN⟩⟩, hrank⟩ := hF
  refine ⟨?_, ?_, ?_⟩
  · exact (SheafOfModules.isFinitePresentation _).prop_of_iso i hfp
  · exact ⟨Z, j, N, hj, hfin, ⟨eN ≪≫ i⟩⟩
  · exact isLocallyFreeWithRank_of_iso ((Scheme.Modules.pushforward _).mapIso i) hrank

/-- Non-degeneracy: `s = x : J → L` is not an isomorphism (`L/s(J) = O/x ≠ 0`), so the point
`xLaumonQ` lies off the locus `Q̃^0` where `r` is the identity. -/
theorem not_isIso_xEmb :
    ¬ IsIso xEmb := by
  intro hiso
  have hzero : IsZero (unitM (Spec ringQ)) :=
    IsZero.of_iso (Functor.map_isZero _ (isZero_cokernel_of_epi xEmb)) pushCokernelXEmb
  have hsec := congrArg (fun ψ : unitM (Spec ringQ) ⟶ unitM (Spec ringQ) ↦
    Scheme.Modules.Hom.app ψ (⊤ : (Spec ringQ).Opens) ((Scheme.ΓSpecIso ringQ).inv 1))
    (hzero.eq_of_src (𝟙 _) 0)
  simp only [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app] at hsec
  have hone : (Scheme.ΓSpecIso ringQ).inv 1 = 0 := hsec
  simpa using congrArg (Scheme.ΓSpecIso ringQ).hom hone

/-- The point `{L = O, s = x : J ↪ L, J = O, J_1 = O, s_0 : Ω^0 = O ≅ J_1}` of Laumon's `Q̃` in
rank `n = 1` on `𝔸¹_ℚ` (`T = Spec ℚ`, `Ω^a = O`): `s` vanishes at `0`, `L/s(J) = O/x`. -/
def xLaumonQ :
    LaumonQ curve baseQ omegaA1 1 where
  sheaf := unitM XT
  sheaf_fp :=
    (SheafOfModules.isFinitePresentation.{0, 0, 0} _).prop_of_iso (unitIsoFree XT).symm
      (isFinitePresentation_free _)
  flag := lineOmegaFlag
  bundle_rank := unitM_rank XT
  emb := xEmb
  emb_mono :=
    inferInstanceAs (Mono xEmb)
  quot :=
    ⟨_, isTorsionFamily_cokernel_xEmb⟩
  sheaf_rank := unitM_rank XT

/-- Exclusion: at the rank-one point `s = x` of `Q̃`, `ν̃(q) = {L, s ∘ s_0}` is not an
isomorphism `Ω^0 ⊠ O_T ≅ L` (`s = x` vanishes at `0`).
Catalogue: rt-con-representable-morphism-q-m-n. -/
theorem not_isIso_nuTilde_hom_xLaumonQ : ¬ IsIso (LaumonQ.nuTilde.obj xLaumonQ).hom := by
  intro hν
  change IsIso (xLaumonQ.flag.bottom ≫ 𝟙 _ ≫ xLaumonQ.emb) at hν
  rw [Category.id_comp] at hν
  have hemb : IsIso xLaumonQ.emb :=
    IsIso.of_isIso_comp_left xLaumonQ.flag.bottom xLaumonQ.emb
  exact not_isIso_xEmb hemb

/-- `A ⊞ A` is the point of any coproduct of two copies of `A`. -/
def biprodIsoCofanPt {C : Type*} [Category C] [Preadditive C]
    {A : C} [HasBinaryBiproduct A A] {t : Cofan fun _ : ULift.{0} (Fin 2) ↦ A}
    (ht : IsColimit t) : A ⊞ A ≅ t.pt where
  hom := biprod.desc (t.inj ⟨0⟩) (t.inj ⟨1⟩)
  inv := Cofan.IsColimit.desc ht fun k ↦ if k.down = 0 then biprod.inl else biprod.inr
  hom_inv_id := by
    refine biprod.hom_ext' _ _ ?_ ?_ <;> simp [Cofan.IsColimit.fac]
  inv_hom_id := by
    refine Cofan.IsColimit.hom_ext ht _ _ ?_
    rintro ⟨k⟩
    fin_cases k <;> simp [reassoc_of% Cofan.IsColimit.fac]

/-- `O ⊞ O ≅ O^2` on `X_T`. -/
def biprodIsoFree :
    (unitM XT ⊞ unitM XT : XT.Modules) ≅
      (SheafOfModules.free (ULift.{0} (Fin 2)) : XT.Modules) :=
  biprodIsoCofanPt (C := XT.Modules)
    (A := unitM XT) (SheafOfModules.isColimitFreeCofan _)

/-- `O²` is locally free of rank two. -/
theorem biprod_rank :
    IsLocallyFreeWithRank (fun _ ↦ 2) (unitM XT ⊞ unitM XT) := fun z ↦
  ⟨_, 𝟙 _, inferInstance, ⟨z, rfl⟩, ⟨Scheme.Modules.restrictFunctorId.app _ ≪≫
    biprodIsoFree⟩⟩

/-- The steps `0 ⊂ O e_1 ⊂ O² = O² = ⋯` of the standard flag of `O²`. -/
def twoStep : ℕ → XT.Modules
  | 0 => 0
  | 1 => unitM XT
  | _ + 2 => unitM XT ⊞ unitM XT

/-- The inclusions `0 ⊂ O e_1 ⊂ O²` of the standard flag. -/
def twoIncl : ∀ i, twoStep i ⟶ twoStep (i + 1)
  | 0 => 0
  | 1 =>
    (biprod.inl : unitM XT ⟶ unitM XT ⊞ unitM XT)
  | _ + 2 =>
    𝟙 (unitM XT ⊞ unitM XT)

/-- `F_1 → F_1/F_0` is an isomorphism (`F_0 = 0`). -/
theorem isIso_π_twoIncl :
    IsIso (cokernel.π (twoIncl 0)) :=
  cokernel.π_of_zero rfl

/-- `F_1 ≅ F_1/F_0`. -/
def twoπIso :
    twoStep 1 ≅ cokernel (twoIncl 0) :=
  @asIso _ _ _ _
    (cokernel.π (twoIncl 0)) isIso_π_twoIncl

/-- The standard flag `0 ⊂ O e_1 ⊂ O²` on `X_T`. -/
def twoFlag :
    Flag curve baseQ 2 where
  step := twoStep
  incl := twoIncl
  mono
    | 0 =>
      mono_of_source_iso_zero _ (Iso.refl _)
    | 1 =>
      inferInstanceAs (Mono (biprod.inl : unitM XT ⟶ unitM XT ⊞ unitM XT))
    | _ + 2 =>
      inferInstanceAs (Mono (𝟙 (unitM XT ⊞ unitM XT)))
  bot := isZero_zero _
  stable
    | 0, hj => absurd hj (by omega)
    | 1, hj => absurd hj (by omega)
    | _ + 2, _ =>
      inferInstanceAs (IsIso (𝟙 (unitM XT ⊞ unitM XT)))

/-- `Ω^1 ⊠ O_T = O ≅ O e_1 = F_1/F_0`. -/
def twoGr0 :
    family.const curve baseQ (unitM _) ≅ cokernel (twoIncl 0) :=
  (constUnitIso curve baseQ).symm ≪≫
    twoπIso

/-- `Ω^0 ⊠ O_T = O ≅ O² / O e_1 = F_2/F_1`. -/
def twoGr1 :
    family.const curve baseQ (unitM _) ≅ cokernel (twoIncl 1) :=
  (constUnitIso curve baseQ).symm ≪≫
    (cokernelBiprodInlIso (X := unitM XT) (Y := unitM XT)).symm

/-- The `Ω`-flag `0 ⊂ O e_1 ⊂ O²` with its graded pieces. -/
def twoOmegaFlag :
    OmegaFlag curve baseQ omegaA1 2 where
  toFlag := twoFlag
  gr
    | 0, _ => twoGr0
    | 1, _ => twoGr1
    | _ + 2, hj => absurd hj (by omega)

/-- `s = diag(x, 1) : O² → O²`. -/
abbrev diagEmb :
    unitM XT ⊞ unitM XT ⟶ unitM XT ⊞ unitM XT :=
  biprod.map xEmb (𝟙 _)

instance : Mono diagEmb := by
  constructor
  intro Z a b hab
  refine biprod.hom_ext _ _ ?_ ?_
  · rw [← cancel_mono xEmb]
    simpa using congrArg (· ≫ biprod.fst) hab
  · simpa using congrArg (· ≫ biprod.snd) hab

/-- `O² → O → O/x` kills `diag(x, 1)`. -/
lemma diagEmb_fst_π :
    diagEmb ≫ biprod.fst ≫ cokernel.π xEmb = 0 := by
  rw [biprod.map_fst_assoc, cokernel.condition]
  exact comp_zero

/-- A map killing `diag(x, 1)` kills `O e_2`. -/
lemma inr_comp_of_diagEmb {W : XT.Modules}
    {l : unitM XT ⊞ unitM XT ⟶ W} (hl : diagEmb ≫ l = 0) :
    biprod.inr ≫ l = 0 := by
  have hinr := congrArg (biprod.inr ≫ ·) hl
  simpa [biprod.inr_map_assoc] using hinr

/-- `O² → O → O/x` is a cokernel of `diag(x, 1)`. -/
def diagCofork :
    IsColimit (CokernelCofork.ofπ _ diagEmb_fst_π) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun g hg ↦ cokernel.desc xEmb (biprod.inl ≫ g) (by
      rw [← Category.assoc, ← biprod.inl_map xEmb (𝟙 (unitM XT)), Category.assoc, hg,
        comp_zero]))
    (fun g hg ↦ by
      refine biprod.hom_ext' _ _ ?_ ?_
      · simp
      · simp [inr_comp_of_diagEmb hg])
    (fun g hg l hl ↦ by
      subst hl
      apply coequalizer.hom_ext
      simp [coequalizer_as_cokernel])

/-- `L/s(J) = O²/diag(x, 1) ≅ O/x`. -/
def diagCokernelIso :
    cokernel diagEmb ≅ cokernel xEmb :=
  IsColimit.coconePointUniqueUpToIso
    (colimit.isColimit _) diagCofork

/-- The point `{L = O², s = diag(x, 1) : J ↪ L, J = O², J_1 = O e_1}` of Laumon's `Q̃` in rank
`n = 2` on `𝔸¹_ℚ` (`T = Spec ℚ`, `Ω^a = O`): `L/s(J) = O/x`, a torsion family of length one at
`0`, and `s(J_1) = x O e_1` is not saturated in `L`. -/
def diagLaumonQ :
    LaumonQ curve baseQ omegaA1 2 where
  sheaf := unitM XT ⊞ unitM XT
  sheaf_fp :=
    (SheafOfModules.isFinitePresentation.{0, 0, 0} _).prop_of_iso biprodIsoFree.symm
      (isFinitePresentation_free _)
  flag := twoOmegaFlag
  bundle_rank := biprod_rank
  emb := diagEmb
  emb_mono :=
    inferInstanceAs (Mono diagEmb)
  quot :=
    ⟨_, isTorsionFamily_of_iso' diagCokernelIso.symm
      isTorsionFamily_cokernel_xEmb⟩
  sheaf_rank := biprod_rank

/-- The maps `J_j → F_j` of `r(q)`: `x` on `J_1 = O e_1`, `diag(x, 1)` on `J_2 = O²`. -/
def diagMap : ∀ i, twoStep i ⟶ twoStep i
  | 0 => 𝟙 _
  | 1 => xEmb
  | _ + 2 => diagEmb

/-- `J_j → F_j` commutes with the flags. -/
lemma diagMap_comm : ∀ i, twoIncl i ≫ diagMap (i + 1) = diagMap i ≫ twoIncl i
  | 0 => by
    change (0 : twoStep 0 ⟶ unitM XT) ≫ xEmb = 𝟙 _ ≫ 0
    simp
  | 1 => biprod.inl_map _ _
  | _ + 2 => by
    change 𝟙 _ ≫ diagEmb = diagEmb ≫ 𝟙 _
    simp

/-- The sections of `r(q)`, induced by `s_j` and `J_j → F_j`. -/
def diagSec : ∀ i, family.const curve baseQ (unitM _) ⟶ cokernel (twoIncl i)
  | 0 => twoGr0.hom ≫
      cokernel.map _ _ (diagMap 0) (diagMap 1) (diagMap_comm 0)
  | 1 => twoGr1.hom ≫
      cokernel.map _ _ (diagMap 1) (diagMap 2) (diagMap_comm 1)
  | _ + 2 => 0

/-- `s''_0` is `O ≅ O`, then `x`, then `F_1 ≅ F_1/F_0`. -/
lemma diagSec_zero : diagSec 0 =
    (constUnitIso curve baseQ).inv ≫ xEmb ≫ cokernel.π (twoIncl 0) := by
  have hπ := isIso_π_twoIncl
  have hmap : cokernel.map (twoIncl 0) (twoIncl 0) (diagMap 0) (diagMap 1) (diagMap_comm 0) =
      inv (cokernel.π (twoIncl 0)) ≫
        xEmb ≫ cokernel.π (twoIncl 0) := by
    rw [IsIso.eq_inv_comp]
    simp only [cokernel.π_desc]
    rfl
  change twoGr0.hom ≫
    cokernel.map _ _ _ _ _ = _
  rw [hmap]
  refine comp_inv_cancel
    (constUnitIso curve baseQ).inv (cokernel.π (twoIncl 0)) isIso_π_twoIncl
    (xEmb ≫ cokernel.π (twoIncl 0))

/-- `diag(x, 1)` induces the identity on `F_2/F_1 = O² / O e_1`. -/
lemma cokernel_map_twoIncl_one : cokernel.map (twoIncl 1) (twoIncl 1)
    (diagMap 1) (diagMap 2) (diagMap_comm 1) = 𝟙 _ := by
  apply coequalizer.hom_ext
  change cokernel.π _ ≫ cokernel.map _ _ _ _ _ =
    cokernel.π _ ≫ 𝟙 _
  rw [cokernel.π_desc]
  rw [Category.comp_id]
  apply biprod.hom_ext'
  · change biprod.inl ≫ biprod.map xEmb (𝟙 _) ≫
      cokernel.π (twoIncl 1) = biprod.inl ≫ cokernel.π (twoIncl 1)
    erw [biprod.inl_map_assoc]
    change xEmb ≫ twoIncl 1 ≫ cokernel.π (twoIncl 1) =
      twoIncl 1 ≫ cokernel.π (twoIncl 1)
    have hcond := cokernel.condition (twoIncl 1)
    exact ((congrArg (xEmb ≫ ·) hcond).trans comp_zero).trans hcond.symm
  · change biprod.inr ≫ biprod.map xEmb (𝟙 _) ≫
      cokernel.π (twoIncl 1) = biprod.inr ≫ cokernel.π (twoIncl 1)
    erw [biprod.inr_map_assoc,
      Category.id_comp]

/-- `s''_1` is the graded piece `Ω^0 ⊠ O_T ≅ F_2/F_1`. -/
lemma diagSec_one :
    diagSec 1 = twoGr1.hom := by
  change twoGr1.hom ≫ _ = _
  rw [cokernel_map_twoIncl_one]
  exact Category.comp_id _

/-- `r(q)` for `q = diagLaumonQ`: the standard flag `0 ⊂ F_1 = O e_1 ⊂ F_2 = O²` in naive
`Q`, with `s''_0 = x ∘ s_0` (cokernel `O/x`) and `s''_1` an isomorphism. -/
def diagNaiveQ :
    NaiveQ curve baseQ omegaA1 2 where
  flag := twoFlag
  top_rank := biprod_rank
  gr_rank
    | 0, _ =>
      isLocallyFreeWithRank_of_iso twoπIso (unitM_rank XT)
    | 1, _ =>
      isLocallyFreeWithRank_of_iso
        (cokernelBiprodInlIso (X := unitM XT) (Y := unitM XT)).symm
        (unitM_rank XT)
    | _ + 2, hj => absurd hj (by omega)
  sec := diagSec
  sec_mono
    | 0, _ => by
      rw [diagSec_zero]
      refine mono_comp_three _ xEmb _ inferInstance inferInstance isIso_π_twoIncl
    | 1, _ => by
      rw [diagSec_one]
      exact @IsIso.mono_of_iso _ _ _ _ _ (Iso.isIso_hom twoGr1)
    | _ + 2, hj => absurd hj (by omega)
  sec_quot
    | 0, _ => ⟨_, isTorsionFamily_of_iso'
        (cokernel.mapIso xEmb (diagSec 0) (constUnitIso curve baseQ) twoπIso
          (by simp [diagSec_zero, twoπIso]))
        isTorsionFamily_cokernel_xEmb⟩
    | 1, _ => by
      rw [diagSec_one]
      refine ⟨_, isTorsionFamily_of_isZero (@isZero_cokernel_of_epi _ _ _ _ _ _
        (@IsIso.epi_of_iso _ _ _ _ _
          (Iso.isIso_hom twoGr1)) _)⟩
    | _ + 2, hj => absurd hj (by omega)

/-- The graph of Laumon's `r : Q̃ → Q` at the rank-two point `diagLaumonQ` (`L = J = O²`,
`J_1 = O e_1`, `s = diag(x, 1)`): `r(q)` is the flag `0 ⊂ F_1 = O e_1 ⊂ F_2 = L`, the saturation
of `s(J_1) = x O e_1 ⊊ O e_1` (`J_1 → F_1` is `x`, not an isomorphism:
`not_isIso_diagSaturation_map_one`), with `F_2 ≅ L` the identity, `s''_0 = x ∘ s_0` and
`s''_1 = s_1`. -/
def diagSaturation :
    LaumonQ.Saturation diagLaumonQ where
  target := diagNaiveQ
  top := Iso.refl _
  map := diagMap
  map_comm := diagMap_comm
  map_top := Category.comp_id _
  sec_eq
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, hj => absurd hj (by omega)

/-- Helper (non-degeneracy): in `diagSaturation` the map `J_1 → F_1` is `x`, not an isomorphism,
so `r` genuinely saturates `s(J_1)`. -/
theorem not_isIso_diagSaturation_map_one : ¬ IsIso (diagSaturation.map 1) :=
  fun hmap ↦ not_isIso_xEmb hmap

end LaumonModels

end ParabolicSanity

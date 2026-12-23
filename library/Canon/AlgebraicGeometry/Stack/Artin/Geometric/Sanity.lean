import Canon.AlgebraicGeometry.Stack.Artin.Geometric
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.RingHom.Smooth

universe w u

open CategoryTheory Limits MonoidalCategory HomologicalComplex

noncomputable section

namespace AlgebraicGeometry.GeometricSanity

variable {S : Scheme.{u}}

/-- A scheme `X` over `S` as an Artin stack, the trivial groupoid `X ⇉ X`. -/
def ofScheme {X : Scheme.{u}} (p : X ⟶ S) : ArtinStack S where
  obj := X
  arr := X
  toBase := p
  src := 𝟙 X
  tgt := 𝟙 X
  unit := 𝟙 X
  inv := 𝟙 X
  comp := pullback.fst (𝟙 X) (𝟙 X)
  src_toBase := rfl
  unit_src := Category.id_comp _
  unit_tgt := Category.id_comp _
  inv_src := Category.id_comp _
  inv_tgt := Category.id_comp _
  comp_src := pullback.condition
  comp_tgt := rfl
  unit_comp := (pullback.lift_fst _ _ _).trans (Category.id_comp _)
  comp_unit := pullback.lift_fst _ _ _
  inv_comp := (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm
  comp_inv := (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm
  assoc := (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  smooth_src := inferInstance
  smooth_tgt := inferInstance

/-- A scheme, as an Artin stack, is quasi-compact iff it is a quasi-compact scheme.
Catalogue: rt-def-quasi-compactness-quasi-separatedness-k-artin-stacks-k-repre. -/
theorem isQuasiCompact_ofScheme_iff {X : Scheme.{u}} (p : X ⟶ S) :
    (ofScheme p).IsQuasiCompact ↔ CompactSpace X := by
  change _ ↔ CompactSpace (ofScheme p).obj
  constructor
  · rintro ⟨V, hV, hx⟩
    have hV' : (V : Set (ofScheme p).obj) = Set.univ := Set.eq_univ_of_forall fun x => by
      obtain ⟨r, hr, rfl⟩ := hx x
      exact hr
    rw [← isCompact_univ_iff, ← hV']
    exact hV
  · intro h
    refine ⟨⊤, by simpa using isCompact_univ_iff.mpr h, fun x => ⟨x, by simp, rfl⟩⟩

/-- GR's definition in its affine form: an affine open of the atlas meeting every orbit (a smooth
atlas by an affine scheme) makes the stack quasi-compact.
Catalogue: rt-def-quasi-compactness-quasi-separatedness-k-artin-stacks-k-repre. -/
theorem isQuasiCompact_of_isAffineOpen (𝒳 : ArtinStack S) (V : 𝒳.obj.Opens)
    (hV : IsAffineOpen V) (h : ∀ x : 𝒳.obj, ∃ r : 𝒳.arr, 𝒳.src r ∈ V ∧ 𝒳.tgt r = x) :
    𝒳.IsQuasiCompact :=
  ⟨V, hV.isCompact, h⟩

/-- A scheme `X → S`, as an Artin stack, is quasi-separated iff `X → S` is quasi-separated.
Catalogue: rt-def-quasi-compactness-quasi-separatedness-k-artin-stacks-k-repre. -/
theorem isQuasiSeparated_ofScheme_iff {X : Scheme.{u}} (p : X ⟶ S) :
    (ofScheme p).IsQuasiSeparated ↔ QuasiSeparated p := by
  rw [quasiSeparated_iff]
  constructor
  · intro h
    exact h.quasiCompact_diagonal
  · intro h
    exact ⟨h, show QuasiSeparated (pullback.diagonal p) from inferInstance⟩

/-- An Artin stack with affine diagonal (Beilinson–Drinfeld's condition (310)) is quasi-separated.
Catalogue: rt-def-quasi-compactness-quasi-separatedness-k-artin-stacks-k-repre. -/
theorem isQuasiSeparated_of_hasAffineDiagonal (𝒳 : ArtinStack S) (h : 𝒳.HasAffineDiagonal) :
    𝒳.IsQuasiSeparated :=
  have : IsAffineHom 𝒳.diagonal := h
  ⟨inferInstance, inferInstance⟩

section Classifying

open MonObj

variable (G : Over S) [GrpObj G]

/-- The presentation `G ⇉ S` of the classifying stack `BG = [S/G]` of a smooth group
scheme `G` over `S`: source and target the structure map, composition the multiplication. -/
def classifying (hG : Smooth G.hom) : ArtinStack S where
  obj := S
  arr := G.left
  toBase := 𝟙 S
  src := G.hom
  tgt := G.hom
  unit := η[G].left
  inv := ι[G].left
  comp := μ[G].left
  src_toBase := rfl
  unit_src := Over.w η[G]
  unit_tgt := Over.w η[G]
  inv_src := Over.w ι[G]
  inv_tgt := Over.w ι[G]
  comp_src := (Over.w μ[G]).trans pullback.condition
  comp_tgt := Over.w μ[G]
  unit_comp := congrArg CommaMorphism.left (one_mul (𝟙 G))
  comp_unit := congrArg CommaMorphism.left (mul_one (𝟙 G))
  inv_comp := (congrArg CommaMorphism.left (inv_mul_cancel (𝟙 G)) :)
  comp_inv := (congrArg CommaMorphism.left (mul_inv_cancel (𝟙 G)) :)
  assoc := by
    let t : pullback (pullback.snd G.hom G.hom ≫ G.hom) G.hom ⟶ S := pullback.snd _ _ ≫ G.hom
    have hb : (pullback.fst _ _ ≫ pullback.snd G.hom G.hom) ≫ G.hom = t := by
      rw [Category.assoc]; exact pullback.condition
    have ha : (pullback.fst _ _ ≫ pullback.fst G.hom G.hom) ≫ G.hom = t := by
      rw [Category.assoc, pullback.condition (f := G.hom), ← Category.assoc]; exact hb
    let a : Over.mk t ⟶ G := Over.homMk _ ha
    let b : Over.mk t ⟶ G := Over.homMk _ hb
    let c : Over.mk t ⟶ G := Over.homMk (pullback.snd _ _) rfl
    have hP : pullback.fst (pullback.snd G.hom G.hom ≫ G.hom) G.hom =
        pullback.lift a.left b.left (ha.trans hb.symm) := by
      apply pullback.hom_ext
      · exact (pullback.lift_fst _ _ _).symm
      · exact (pullback.lift_snd _ _ _).symm
    have hL : pullback.fst (pullback.snd G.hom G.hom ≫ G.hom) G.hom ≫ μ[G].left =
        (a * b).left := by
      rw [hP]; rfl
    simp only [hL]
    exact congrArg CommaMorphism.left (mul_assoc a b c)
  smooth_src := hG
  smooth_tgt := hG

end Classifying

/-- On the empty scheme every complex of `O_Y`-modules is perfect.
Catalogue: rt-def-perfect-complex-6. -/
theorem isPerfectComplex_of_isEmpty (Y : Scheme.{u}) [IsEmpty Y]
    (K : CochainComplex Y.Modules ℤ) : Y.IsPerfectComplex K :=
  fun y => isEmptyElim y

/-- The structure sheaf `O_Y` as an object of `Y.Modules`. -/
def unitModule (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

/-- The complex with `O_Y` in every degree and zero differentials. -/
def constUnitComplex (Y : Scheme.{u}) : CochainComplex Y.Modules ℤ where
  X _ := unitModule Y
  d _ _ := 0

/-- On a nonempty scheme the complex with `O_Y` in every degree and zero differentials is not
perfect: a perfect complex is locally quasi-isomorphic to a bounded one, but this one has
cohomology `O_U ≠ 0` in every degree on every nonempty open `U`.
Catalogue: rt-def-perfect-complex-6. -/
theorem not_isPerfectComplex_constUnitComplex (Y : Scheme.{u}) [Nonempty Y] :
    ¬ Y.IsPerfectComplex (constUnitComplex Y) := by
  intro h
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨U, hyU, E, L, p, q, hp, hq, ⟨a, b, hab⟩, -⟩ := h y
  have hE : E.ExactAt (b + 1) :=
    ShortComplex.exact_of_isZero_X₂ (S := E.sc (b + 1)) (hab _ (Or.inr (lt_add_one b)))
  have hL : L.ExactAt (b + 1) := (exactAt_iff_of_quasiIsoAt p (b + 1)).2 hE
  have hK := (exactAt_iff_of_quasiIsoAt q (b + 1)).1 hL
  have hZ : IsZero ((Scheme.Modules.restrictFunctor U.ι).obj (unitModule Y)) :=
    ShortComplex.Exact.isZero_of_both_zeros hK (by simp [constUnitComplex]; rfl)
      (by simp [constUnitComplex]; rfl)
  have hy : y ∈ U.ι ''ᵁ ⊤ := by simpa using hyU
  have : Nonempty (U.ι ''ᵁ ⊤ : Y.Opens) := ⟨⟨y, hy⟩⟩
  have h1 := congrArg (fun φ => (Scheme.Modules.Hom.app φ ⊤).hom
      (show Γ((Scheme.Modules.restrictFunctor U.ι).obj (unitModule Y), ⊤) from
        (1 : Γ(Y, U.ι ''ᵁ ⊤)))) (hZ.eq_of_src (𝟙 _) 0)
  have h2 : (1 : Γ(Y, U.ι ''ᵁ ⊤)) = 0 := h1
  exact one_ne_zero h2

/-- The free module on the empty type is zero. -/
theorem isZero_free_pEmpty {X : Scheme.{u}} :
    IsZero (SheafOfModules.free (R := X.ringCatSheaf) PEmpty) := by
  rw [IsZero.iff_id_eq_zero]
  exact (SheafOfModules.freeHomEquiv _).injective (funext fun i => i.elim)

/-- On any scheme, `O_Y` placed in degree `0` is a perfect complex: it is itself a finite complex
of finite free modules (of rank one in degree `0`, zero elsewhere).
Catalogue: rt-def-perfect-complex-6. -/
theorem isPerfectComplex_single_unit (Y : Scheme.{u}) :
    Y.IsPerfectComplex ((HomologicalComplex.single Y.Modules (ComplexShape.up ℤ) 0).obj
      (SheafOfModules.unit Y.ringCatSheaf)) := by
  intro y
  refine ⟨⊤, trivial, _, _, 𝟙 _, 𝟙 _, inferInstance, inferInstance, ⟨0, 0, fun n hn => ?_⟩,
    fun n => ?_⟩
  · exact Functor.map_isZero (Scheme.Modules.restrictFunctor _)
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by rcases hn with h | h <;> omega))
  · by_cases hn : n = 0
    · subst hn
      refine ⟨PUnit, inferInstance, ⟨?_⟩⟩
      exact (Scheme.Modules.restrictFunctor _).mapIso
          (HomologicalComplex.singleObjXSelf _ _ _) ≪≫ Scheme.Modules.restrictUnitIso _ ≪≫
        (coproductUniqueIso fun _ : PUnit => SheafOfModules.unit _).symm
    · exact ⟨PEmpty, inferInstance, ⟨(Functor.map_isZero (Scheme.Modules.restrictFunctor _)
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)).iso isZero_free_pEmpty⟩⟩

/-- In `Perf(Y)` quasi-isomorphisms are invertible: a quasi-isomorphism `f : K → L` of perfect
complexes gives an isomorphism `Q K ≅ Q L` in `Perf(Y)` (morphisms are derived morphisms).
Catalogue: rt-def-perfect-complex-6. -/
theorem isIso_perf_of_quasiIso (Y : Scheme.{u}) [HasDerivedCategory.{w} Y.Modules]
    {K L : CochainComplex Y.Modules ℤ} (hK : Y.IsPerfectComplex K) (hL : Y.IsPerfectComplex L)
    (f : K ⟶ L) [QuasiIso f] :
    IsIso (X := (⟨DerivedCategory.Q.obj K, K, hK, ⟨Iso.refl _⟩⟩ : Y.Perf))
      (Y := ⟨DerivedCategory.Q.obj L, L, hL, ⟨Iso.refl _⟩⟩)
      (ObjectProperty.homMk (DerivedCategory.Q.map f)) := by
  have : IsIso (DerivedCategory.Q.map f) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]; infer_instance
  rw [← isIso_iff_of_reflects_iso _ (ObjectProperty.ι _)]
  exact this

section Gm

open LaurentPolynomial Polynomial

/-- The multiplicative group `𝔾ₘ = Spec ℤ[T, T⁻¹]` over `Spec ℤ`. -/
abbrev gm : Over (Spec (CommRingCat.of ℤ)) :=
  (Spec (CommRingCat.of ℤ[T;T⁻¹])).asOver (Spec (CommRingCat.of ℤ))

/-- `𝔾ₘ → Spec ℤ` is smooth. -/
theorem smooth_gm : Smooth gm.hom := by
  have : Algebra.Smooth ℤ ℤ[X] := {}
  have : Algebra.Smooth ℤ[X] ℤ[T;T⁻¹] := Algebra.Smooth.of_isLocalization_Away (X : ℤ[X])
  have : Algebra.Smooth ℤ ℤ[T;T⁻¹] := Algebra.Smooth.comp ℤ ℤ[X] ℤ[T;T⁻¹]
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℤ[T;T⁻¹])))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom, RingHom.smooth_algebraMap]
  exact this

attribute [local instance] ModObj.trivialAction in
/-- `B𝔾ₘ = [Spec ℤ / 𝔾ₘ]`, the trivial action of the positive-dimensional smooth group `𝔾ₘ` on
the point, is a finite-type quotient model.
Catalogue: rt-con-finite-type-artin-stack-models-x-n-l-shv-n-l. -/
theorem exists_model_gm :
    ∃ M : FiniteTypeQuotientModel (Spec (CommRingCat.of ℤ)), M.group = gm :=
  ⟨{ group := gm
     space := Over.mk (𝟙 _)
     smooth_group := smooth_gm
     isAffineHom_group := by
       change IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℤ[T;T⁻¹])))
       infer_instance
     locallyOfFiniteType_space := by change LocallyOfFiniteType (𝟙 _); infer_instance
     quasiCompact_space := by change QuasiCompact (𝟙 _); infer_instance }, rfl⟩

/-- The base `Spec ℤ`. -/
abbrev specZ : Scheme.{0} := Spec (CommRingCat.of ℤ)

/-- The classifying stack `B𝔾ₘ = [Spec ℤ / 𝔾ₘ]`, presented by the groupoid `𝔾ₘ ⇉ Spec ℤ`. -/
def bGm : ArtinStack specZ := classifying gm smooth_gm

/-- `B𝔾ₘ` has affine diagonal: `𝔾ₘ → Spec ℤ ×_ℤ Spec ℤ` is a morphism of affine schemes. -/
theorem hasAffineDiagonal_bGm : bGm.HasAffineDiagonal := by
  change IsAffineHom (pullback.lift gm.hom gm.hom _ : gm.left ⟶ pullback (𝟙 specZ) (𝟙 specZ))
  have e : (pullback.lift gm.hom gm.hom rfl : gm.left ⟶ pullback (𝟙 specZ) (𝟙 specZ)) =
      gm.hom ≫ inv (pullback.fst (𝟙 specZ) (𝟙 specZ)) := by
    rw [IsIso.eq_comp_inv, pullback.lift_fst]
  rw [e]
  have : IsAffineHom gm.hom := by
    change IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℤ[T;T⁻¹])))
    infer_instance
  infer_instance

/-- The classifying stack `B𝔾ₘ = [Spec ℤ / 𝔾ₘ]` is quasi-separated: its diagonal is affine, hence
quasi-compact and quasi-separated (cf. Ch. 2, §4.1.9 of the source, on the Artin stack `B𝔾ₘ`
with positive-dimensional stabiliser `𝔾ₘ`).
Catalogue: rt-def-quasi-compactness-quasi-separatedness-k-artin-stacks-k-repre. -/
theorem isQuasiSeparated_bGm : bGm.IsQuasiSeparated :=
  isQuasiSeparated_of_hasAffineDiagonal bGm hasAffineDiagonal_bGm

/-- The affine line `𝔸¹ = Spec ℤ[ℕ] = Spec ℤ[X]` over `Spec ℤ`, a monoid scheme under
multiplication (`X ↦ X ⊗ X`). -/
abbrev a1 : Over specZ := (Spec (CommRingCat.of (AddMonoidAlgebra ℤ ℕ))).asOver specZ

/-- The inclusion `𝔾ₘ → 𝔸¹` of monoid schemes, `Spec` of `ℤ[ℕ] → ℤ[ℤ]`, `X ↦ T`. -/
def gmToA1 : gm ⟶ a1 :=
  ((bialgSpec (CommRingCat.of ℤ)).map (CommBialgCat.ofHom
    (AddMonoidAlgebra.mapDomainBialgHom ℤ (Nat.castAddMonoidHom ℤ))).op).hom

instance : IsMonHom gmToA1 := Mon.Hom.isMonHom_hom _

/-- The scaling action of `𝔾ₘ` on `𝔸¹`, the regular action of the multiplicative monoid
`𝔸¹` restricted along `𝔾ₘ → 𝔸¹` (on coordinates `X ↦ T ⊗ X`). -/
instance scaling : ModObj gm a1 :=
  letI : ModObj a1 a1 := .regular a1
  Mod.scalarRestriction gmToA1 a1

open MonObj in
/-- The scaling action is `(t, x) ↦ t x`: include `t` into `𝔸¹`, then multiply in `𝔸¹`. -/
theorem smul_scaling : γ[gm, a1] = gmToA1 ▷ a1 ≫ μ[a1] := rfl

/-- `[𝔸¹ / 𝔾ₘ]`, the quotient of `𝔸¹` by `𝔾ₘ` acting by scaling, as a finite-type
quotient model `X̄ = X_n^l / G_N` over `Spec ℤ` (`G_N = 𝔾ₘ` smooth affine, `X_n^l = 𝔸¹` of finite
type); Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §7.3.3.
Catalogue: rt-con-finite-type-artin-stack-models-x-n-l-shv-n-l. -/
def scalingModel : FiniteTypeQuotientModel specZ where
  group := gm
  space := a1
  smooth_group := smooth_gm
  isAffineHom_group := by
    change IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℤ[T;T⁻¹])))
    infer_instance
  locallyOfFiniteType_space := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℤ (AddMonoidAlgebra ℤ ℕ))))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom,
      RingHom.finiteType_algebraMap]
    infer_instance
  quasiCompact_space := by
    change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap ℤ (AddMonoidAlgebra ℤ ℕ))))
    infer_instance

/-- Over `Spec ℤ` the space `X_n^l` of a finite-type quotient model is quasi-compact, so e.g. an
infinite disjoint union of copies of `Spec ℤ` is not the space of a model.
Catalogue: rt-con-finite-type-artin-stack-models-x-n-l-shv-n-l. -/
theorem compactSpace_space_of_specZ (M : FiniteTypeQuotientModel specZ) :
    CompactSpace M.space.left := by
  have := M.quasiCompact_space
  exact QuasiCompact.compactSpace_of_compactSpace M.space.hom

end Gm

attribute [local instance] ModObj.trivialAction in
/-- The point `[S / 1]` (trivial group acting on `S`) is a finite-type quotient model.
Catalogue: rt-con-finite-type-artin-stack-models-x-n-l-shv-n-l. -/
theorem exists_model_point (S : Scheme.{u}) :
    ∃ M : FiniteTypeQuotientModel S, M.group = 𝟙_ (Over S) ∧ M.space = Over.mk (𝟙 S) :=
  ⟨{ group := 𝟙_ (Over S)
     space := Over.mk (𝟙 S)
     smooth_group := by change Smooth (𝟙 S); infer_instance
     isAffineHom_group := by change IsAffineHom (𝟙 S); infer_instance
     locallyOfFiniteType_space := by change LocallyOfFiniteType (𝟙 S); infer_instance
     quasiCompact_space := by change QuasiCompact (𝟙 S); infer_instance }, rfl, rfl⟩

/-- Over a quasi-compact base `S` the Artin stack `X̄ = [X_n^l / G_N]` of a finite-type quotient
model is quasi-compact: its atlas `X_n^l` is quasi-compact (finite type over `S`), and every point
is the target of its identity arrow.
Catalogue: rt-con-finite-type-artin-stack-models-x-n-l-shv-n-l. -/
theorem isQuasiCompact_toArtinStack {S : Scheme.{u}} [CompactSpace S]
    (M : FiniteTypeQuotientModel S) : M.toArtinStack.IsQuasiCompact := by
  have : CompactSpace M.space.left := by
    have := M.quasiCompact_space
    exact QuasiCompact.compactSpace_of_compactSpace M.space.hom
  refine ⟨⊤, by rw [TopologicalSpace.Opens.coe_top]; exact isCompact_univ (X := M.space.left),
    fun x => ⟨M.toArtinStack.unit x, trivial, ?_⟩⟩
  rw [← Scheme.Hom.comp_apply, M.toArtinStack.unit_tgt]
  rfl

/-- Over a base on which `ℓ = 0` (e.g. `S` over `𝔽_ℓ`) every schéma has an empty chart.
Catalogue: rt-not-standing-convention-sch-ma-means-noetherian-separated-algebr. -/
theorem isEmpty_chart_of_isWeilIISchema {ℓ : ℕ} (hS : (ℓ : Γ(S, ⊤)) = 0)
    {F : Sheaf (Scheme.etaleTopology.over S) (Type u)} (h : IsWeilIISchema ℓ F) :
    ∃ P : AlgebraicSpace.Presentation F, IsEmpty P.U.left := by
  obtain ⟨P, -, -, hu⟩ := h
  refine ⟨P, ⟨fun x => ?_⟩⟩
  have h0 : (ℓ : Γ(P.U.left, ⊤)) = 0 := by
    simpa using congrArg (P.U.hom.appTop).hom hS
  have : Nonempty (⊤ : P.U.left.Opens) := ⟨⟨x, by simp⟩⟩
  rw [h0] at hu
  exact not_isUnit_zero hu

/-- A schéma is quasi-separated: its relation `R → U ×_S U` is quasi-compact.
Catalogue: rt-not-standing-convention-sch-ma-means-noetherian-separated-algebr. -/
theorem quasiCompact_relation_of_isWeilIISchema {ℓ : ℕ}
    {F : Sheaf (Scheme.etaleTopology.over S) (Type u)} (h : IsWeilIISchema ℓ F) :
    ∃ P : AlgebraicSpace.Presentation F,
      QuasiCompact (pullback.lift P.s.left P.t.left ((Over.w P.s).trans (Over.w P.t).symm)) := by
  obtain ⟨P, -, hc, -⟩ := h
  exact ⟨P, inferInstance⟩

/-- A schéma is quasi-compact: it has a quasi-compact chart.
Catalogue: rt-not-standing-convention-sch-ma-means-noetherian-separated-algebr. -/
theorem compactSpace_chart_of_isWeilIISchema {ℓ : ℕ}
    {F : Sheaf (Scheme.etaleTopology.over S) (Type u)} (h : IsWeilIISchema ℓ F) :
    ∃ P : AlgebraicSpace.Presentation F, CompactSpace P.U.left := by
  obtain ⟨P, hn, -, -⟩ := h
  exact ⟨P, inferInstance⟩

end AlgebraicGeometry.GeometricSanity

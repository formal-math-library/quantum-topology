import Canon.AlgebraicGeometry.Prestack.QuasiCoherent
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet

namespace AlgebraicGeometry

namespace AffineQCoh

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} (Q : AffineQCoh.{w} V μ)
  (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u)

/-- The empty prestack. -/
noncomputable abbrev emptyPrestack : AffineScheme.{u}ᵒᵖ ⥤ Type u := (Functor.const _).obj PEmpty

/-- `QCoh` of the empty prestack is the point: any two `n`-simplices of `QCoh(∅)` agree. -/
theorem qcoh_empty_eq (n : SimplexCategoryᵒᵖ) (α β : (Q.qcoh emptyPrestack.{u}).obj n) :
    α = β :=
  Subtype.ext (NatTrans.ext (funext fun i => PEmpty.elim i.2))

/-- Test (`QCoh(Spec S) ≃ QCoh(S)`, essential surjectivity of `𝟙^*`): every simplex `σ` of
`QCoh(S)` is the pullback along `𝟙 : S → S` of a simplex of `QCoh(Spec S)`, the family
`(T, g) ↦ g^* σ`. -/
theorem exists_restrict_yoneda_eq (S : AffineScheme.{u}) (n : SimplexCategoryᵒᵖ)
    (σ : (Q.modules S).cat.carrier.obj n) :
    ∃ F : (Q.qcoh (yoneda.obj S)).obj n,
      (Q.restrict (yoneda.obj S) ⟨op S, 𝟙 S⟩).app n F = σ := by
  refine ⟨⟨{ app j := fst _ _ ≫ yonedaEquiv.symm σ ≫ Q.pullback (S := j.1.unop) j.2
             naturality j k u := by
                have hu : u.1.unop ≫ j.2 = k.2 := u.2
                calc _ = fst _ _ ≫ yonedaEquiv.symm σ ≫ Q.pullback k.2 :=
                      whiskerLeft_fst_assoc _ _ _
                  _ = fst _ _ ≫ yonedaEquiv.symm σ ≫ Q.pullback j.2 ≫ Q.pullback u.1.unop := by
                    rw [← Q.pullback_comp, hu]
                  _ = _ := by simp only [Category.assoc]; rfl },
    fun j x e => ?_⟩, ?_⟩
  · have h : lift (const x) (𝟙 ((weight (yoneda.obj S)).obj j)) ≫ fst _ _ ≫
        yonedaEquiv.symm σ ≫ Q.pullback (S := j.1.unop) j.2 =
        const ((yonedaEquiv.symm σ ≫ Q.pullback (S := j.1.unop) j.2).app _ x) := by
      rw [lift_fst_assoc, const_comp]; rfl
    show Nonempty (Edge.mk' ((lift (const x) (𝟙 ((weight (yoneda.obj S)).obj j)) ≫ fst _ _ ≫
      yonedaEquiv.symm σ ≫ Q.pullback (S := j.1.unop) j.2).app _ e)).InvStruct
    rw [h]
    exact ⟨(Edge.InvStruct.invStructId _).ofEq (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ =>
      (Q.modules j.1.unop).cat.carrier.map f.op
        ((yonedaEquiv.symm σ ≫ Q.pullback (S := j.1.unop) j.2).app _ x)) (Subsingleton.elim _ _))⟩
  · show yonedaEquiv (lift (𝟙 _) (const _) ≫ fst _ _ ≫ yonedaEquiv.symm σ ≫
      Q.pullback (𝟙 S)) = σ
    rw [lift_fst_assoc, Category.id_comp, Q.pullback_id, Category.comp_id, Equiv.apply_symm_apply]

/-- The pullback `y^*` to an affine point is monoidal: `y^*(F ⊗ G) = y^*F ⊗ y^*G`. -/
theorem restrict_tensor (i : Y.Elements) (F G : Q.qcoh Y _⦋0⦌) :
    (Q.restrict Y i).app _ ((Q.tensor Y).app _ (F, G)) =
      (Q.monoidal i.1.unop).tensor.app _ ((Q.restrict Y i).app _ F, (Q.restrict Y i).app _ G) :=
  rfl

/-- The pullback of the structure sheaf to an affine point is the structure sheaf:
`y^* O_Y = O_S`. -/
theorem restrict_unit (i : Y.Elements) :
    (Q.restrict Y i).app _ (Q.unit Y) = (Q.monoidal i.1.unop).unit :=
  yonedaEquiv_const _

variable {Y} in
/-- `f^*` along a map of prestacks commutes with `⊗`: `f^*(F ⊗ G) = f^*F ⊗ f^*G`. -/
theorem tensor_pullbackPrestack {Y' : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y' ⟶ Y) :
    Q.tensor Y ≫ Q.pullbackPrestack f =
      (Q.pullbackPrestack f ⊗ₘ Q.pullbackPrestack f) ≫ Q.tensor Y' := by
  ext n : 3
  funext p
  exact Subtype.ext (NatTrans.ext (funext fun i => comp_lift_assoc _ _ _ _))

variable {Y} in
/-- `f^*` along a map of prestacks preserves the unit: `f^* O_Y = O_{Y'}`. -/
theorem pullbackPrestack_unit {Y' : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y' ⟶ Y) :
    (Q.pullbackPrestack f).app _ (Q.unit Y) = Q.unit Y' :=
  Subtype.ext (NatTrans.ext (funext fun _ => comp_const _ _))

variable {Y} in
/-- Pullback to an affine point factors through `f^*`: `y'^* ∘ f^* = (f ∘ y')^*`. -/
theorem pullbackPrestack_restrict {Y' : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y' ⟶ Y)
    (i : Y'.Elements) :
    Q.pullbackPrestack f ≫ Q.restrict Y' i = Q.restrict Y ((CategoryOfElements.map f).obj i) := by
  ext n : 2
  rfl

/-- Degenerate case: for the canonical t-structure on `QCoh(∅)` every object is connective. -/
theorem le_zero_of_isCanonicalTStructure_empty (t : (Q.qcoh emptyPrestack.{u}).TStructure)
    (ht : Q.IsCanonicalTStructure _ t) (F : Q.qcoh emptyPrestack.{u} _⦋0⦌) : t.le 0 F :=
  (ht F).2 fun i => PEmpty.elim i.2

/-- On an affine `Y = Spec S` the canonical t-structure is the standard one on `QCoh(S)`,
`F` connective exactly when `𝟙^* F` is. -/
theorem le_zero_iff_restrict_yoneda (S : AffineScheme.{u})
    (t : (Q.qcoh (yoneda.obj S)).TStructure) (ht : Q.IsCanonicalTStructure (yoneda.obj S) t)
    (F : Q.qcoh (yoneda.obj S) _⦋0⦌) :
    t.le 0 F ↔ (Q.t S).le 0 ((Q.restrict (yoneda.obj S) ⟨op S, 𝟙 S⟩).app _ F) := by
  refine ⟨fun h => (ht F).1 h ⟨op S, 𝟙 S⟩, fun h => (ht F).2 fun j => ?_⟩
  let i₀ : (yoneda.obj S).Elements := ⟨op S, 𝟙 S⟩
  let u : i₀ ⟶ j := ⟨j.2.op, by exact Category.comp_id j.2⟩
  let φ : (Over.map u).obj (Over.mk (𝟙 i₀)) ⟶ Over.mk (𝟙 j) := Over.homMk u (by
    simp only [Over.map_obj_left, Over.mk_left, Over.mk_hom, Category.comp_id, Over.map_obj_hom,
      Category.id_comp])
  let e : (weight (yoneda.obj S)).obj j _⦋1⦌ := ComposableArrows.mk₁ φ
  let x : simplex.obj ⦋0⦌ _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨I⟩ := F.2 j x e
  have h0 : ∀ a b : simplex.obj ⦋0⦌ _⦋0⦌, a = b := fun _ _ =>
    (stdSimplex.obj₀Equiv (n := 0)).injective (Subsingleton.elim (α := Fin 1) _ _)
  have hn := congrArg (fun g => (g).app (op ⦋0⦌)
    (yonedaEquiv (lift (𝟙 _) (const (nerveEquiv.symm (Over.mk (𝟙 i₀)))) :
      simplex.obj ⦋0⦌ ⟶ _ ))) (F.1.naturality u)
  have hsrc : (Q.modules j.1.unop).cat.carrier.δ 1
      ((lift (const x) (𝟙 _) ≫ F.1.app j).app _ e) =
      (Q.pullback j.2).app _ ((Q.restrict (yoneda.obj S) i₀).app _ F) := by
    refine (δ_naturality_apply (F.1.app j) 1 ((lift (const x) (𝟙 _)).app _ e)).symm.trans
      ((congrArg ((F.1.app j).app _) ?_).trans hn)
    exact Prod.ext (h0 _ _) (ComposableArrows.ext₀ rfl)
  have htgt : (Q.modules j.1.unop).cat.carrier.δ 0
      ((lift (const x) (𝟙 _) ≫ F.1.app j).app _ e) =
      (Q.restrict (yoneda.obj S) j).app _ F := by
    refine (δ_naturality_apply (F.1.app j) 0 ((lift (const x) (𝟙 _)).app _ e)).symm.trans
      (congrArg ((F.1.app j).app _) ?_)
    exact Prod.ext (h0 _ _) (ComposableArrows.ext₀ rfl)
  exact Q.le_of_edge (Edge.mk _ hsrc htgt) ⟨I.ofEq rfl⟩ (Q.le_pullback j.2 h)

/-- For the canonical t-structure, the structure sheaf `O_Y` is connective. -/
theorem le_zero_unit (t : (Q.qcoh Y).TStructure) (ht : Q.IsCanonicalTStructure Y t) :
    t.le 0 (Q.unit Y) :=
  (ht _).2 fun i => by
    rw [restrict_unit, Q.unit_eq]
    exact Q.le_point _

end AffineQCoh

/-- Agreement at `n = 0`: `Spec R' → Spec R` is (locally) of finite presentation exactly when
`R'` is a finitely presented `R`-algebra. -/
theorem locallyOfFinitePresentation_spec_map_iff {R S : CommRingCat.{u}} (f : R ⟶ S) :
    LocallyOfFinitePresentation (Spec.map f) ↔ f.hom.FinitePresentation :=
  HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)

/-- Non-example: `Spec R[x₀, x₁, …] → Spec R` (countably many variables, `R ≠ 0`) is not locally of
finite presentation; `R[x₀, x₁, …]` is not even of finite type, as `ℕ →₀ ℕ` is not finitely
generated. -/
theorem not_locallyOfFinitePresentation_spec_map_mvPolynomial (R : CommRingCat.{u})
    [Nontrivial R] : ¬ LocallyOfFinitePresentation
      (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial ℕ R)))) := by
  rw [locallyOfFinitePresentation_spec_map_iff, CommRingCat.hom_ofHom,
    RingHom.finitePresentation_algebraMap]
  intro h
  have hfg : AddMonoid.FG (ℕ →₀ ℕ) :=
    AddMonoidAlgebra.finiteType_iff_fg.1 (Algebra.FiniteType.of_finitePresentation (R := R))
  obtain ⟨⟨s, hs⟩⟩ := hfg
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (s.biUnion Finsupp.support)
  have hle : AddSubmonoid.closure (s : Set (ℕ →₀ ℕ)) ≤ AddMonoidHom.mker (Finsupp.applyAddHom m) :=
    AddSubmonoid.closure_le.2 fun g hg => Finsupp.notMem_support_iff.1 fun h =>
      hm (Finset.mem_biUnion.2 ⟨g, hg, h⟩)
  have h1 := hle (hs ▸ AddSubmonoid.mem_top (Finsupp.single m 1))
  simp only [AddMonoidHom.mem_mker, Finsupp.applyAddHom_apply, Finsupp.single_eq_same,
    one_ne_zero] at h1

end AlgebraicGeometry

namespace AlgebraicGeometry.AffineQCoh

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} (Q : AffineQCoh.{w} V μ)
  (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u)

/-- The tensor product of `QCoh(Y)` is pointwise on families: at an affine point `(S, y)` the
family of `F₁ ⊗ F₂` is the pair of families of `F₁` and `F₂` followed by the tensor product of
`QCoh(S)`; -/
theorem tensor_app_app (n : SimplexCategoryᵒᵖ) (F G : (Q.qcoh Y).obj n) (i : Y.Elements) :
    ((Q.tensor Y).app n (F, G)).1.app i =
      lift (F.1.app i) (G.1.app i) ≫ (Q.monoidal i.1.unop).tensor :=
  rfl

/-- The pullback of the structure sheaf to an affine point `y : S → Y` is `O(S)`, the free
module of rank one: `y^* O_Y = O(S)`. -/
theorem restrict_unit_eq_point (i : Y.Elements) :
    (Q.restrict Y i).app _ (Q.unit Y) = (Q.modules i.1.unop).point :=
  (restrict_unit Q Y i).trans (Q.unit_eq _)

end AlgebraicGeometry.AffineQCoh


namespace AlgebraicGeometry.AffineQCoh

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} (Q : AffineQCoh.{w} V μ)

/-- The global sections of `Spec R` are `R`, so `QCoh(Spec R)` is formed from complexes of
`R`-modules. -/
theorem exists_sections_spec_iso (R : CommRingCat.{u}) :
    Nonempty (AffineScheme.Γ.obj (op (AffineScheme.of (Spec R))) ≅ R) :=
  ⟨Scheme.ΓSpecIso R⟩

/-- A module in degree `-1` is a connective complex. -/
theorem isConnectiveComplex_single_neg_one (S : AffineScheme.{u})
    (M : ModuleCat.{u} (AffineScheme.Γ.obj (op S))) :
    IsConnectiveComplex ((HomologicalComplex.single _ (ComplexShape.up ℤ) (-1)).obj M) :=
  fun i hi => HomologicalComplex.exactAt_single_obj _ (-1) M i (by omega)

/-- Non-example: over `Spec ℤ` the complex `ℤ` in degree `1` is not connective. -/
theorem not_isConnectiveComplex_int_single_one :
    ¬ IsConnectiveComplex (S := AffineScheme.of (Spec (CommRingCat.of ℤ)))
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 1).obj (ModuleCat.of _
        (AffineScheme.Γ.obj (op (AffineScheme.of (Spec (CommRingCat.of ℤ))))))) := by
  intro h
  have h1 := h 1 one_pos
  rw [HomologicalComplex.exactAt_iff_isZero_homology] at h1
  have h2 := h1.of_iso (HomologicalComplex.singleObjHomologySelfIso _ 1 _).symm
  rw [ModuleCat.isZero_iff_subsingleton] at h2
  have := (Scheme.ΓSpecIso (CommRingCat.of ℤ)).commRingCatIsoToRingEquiv.symm.injective
    (Subsingleton.elim (α := AffineScheme.Γ.obj (op (AffineScheme.of (Spec (CommRingCat.of ℤ)))))
      ((Scheme.ΓSpecIso (CommRingCat.of ℤ)).commRingCatIsoToRingEquiv.symm 0)
      ((Scheme.ΓSpecIso (CommRingCat.of ℤ)).commRingCatIsoToRingEquiv.symm 1))
  exact zero_ne_one (α := ℤ) this

/-- The complex `Γ(S, O)` is connective. -/
theorem isConnectiveComplex_sectionsComplex_int :
    IsConnectiveComplex (sectionsComplex (AffineScheme.of (Spec (CommRingCat.of ℤ)))) :=
  fun i hi => HomologicalComplex.exactAt_single_obj _ 0 _ i (by omega)

/-- A module in degree `0` is connective. -/
theorem le_zero_single_zero (S : AffineScheme.{u})
    (M : ModuleCat.{u} (AffineScheme.Γ.obj (op S))) :
    (Q.t S).le 0 ((Q.complexes S).app _
      (nerveEquiv.symm ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M))) :=
  (Q.le_complexes S _).2 fun i hi =>
    HomologicalComplex.exactAt_single_obj _ 0 M i (by omega)

/-- Non-example: a nonzero module in degree `1` is not connective. -/
theorem not_le_zero_single_one (S : AffineScheme.{u})
    (M : ModuleCat.{u} (AffineScheme.Γ.obj (op S))) (hM : ¬ Limits.IsZero M) :
    ¬ (Q.t S).le 0 ((Q.complexes S).app _
      (nerveEquiv.symm ((HomologicalComplex.single _ (ComplexShape.up ℤ) 1).obj M))) := by
  intro h
  have h1 := (Q.le_complexes S _).1 h 1 one_pos
  rw [HomologicalComplex.exactAt_iff_isZero_homology] at h1
  exact hM (h1.of_iso (HomologicalComplex.singleObjHomologySelfIso _ 1 M).symm)

/-- A quasi-isomorphism of complexes gives an equivalence in `QCoh(S)`. -/
theorem isIso_complexes_of_quasiIso (S : AffineScheme.{u}) {K L : ModuleComplex S}
    (φ : K ⟶ L) (hφ : QuasiIso φ) :
    IsIso ((hoFunctor.map (Q.complexes S)).toFunctor.map
      (Truncated.HomotopyCategory.homMk (nerve.edgeMk φ).toTruncated)) :=
  (((Q.isLocalization_complexes S) ⟨_, (Q.modules S).cat.isPresentable.1⟩).2.2
    (ObjectProperty.homMk (Q.complexes S))).1 ⟨𝟙 _, ⟨Bicategory.rightUnitor _⟩⟩
      (nerve.edgeMk φ) hφ

/-- The pullback along a map of affine schemes is a left adjoint. -/
theorem isLeftAdjointMap_pullback {S T : AffineScheme.{u}} (f : S ⟶ T) :
    IsLeftAdjointMap (Q.pullback f) :=
  ⟨(Q.modules T).cat.isPresentable.1, (Q.modules S).cat.isPresentable.1,
    (Q.pullback_adjoint f).elim fun a => Bicategory.IsLeftAdjoint.mk a⟩

/-- Base change of `Γ(T, O)` is `Γ(S, O)`: the pullback of the complex `Γ(T, O)` is equivalent
to the free module of rank one of `QCoh(S)`. -/
theorem exists_pullback_sectionsComplex {S T : AffineScheme.{u}} (f : S ⟶ T) :
    ∃ e : Edge ((Q.pullback f).app _
      ((Q.complexes T).app _ (nerveEquiv.symm (sectionsComplex T)))) (Q.modules S).point,
      Nonempty e.InvStruct := by
  obtain ⟨e, ⟨I⟩⟩ := Q.complexes_point T
  have h : (Q.pullback f).app _ (Q.modules T).point = (Q.modules S).point := by
    rw [← Q.unit_eq T, ← Q.unit_eq S]
    exact Q.pullback_unit f
  exact ⟨(e.map (Q.pullback f)).ofEq rfl h, ⟨(I.map (Q.pullback f)).ofEq rfl⟩⟩

/-- The map of weights sends the point `y` of `Y'` over itself to the point `f ∘ y` of `Y` over
itself. -/
theorem weightMap_vertex {Y Y' : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y' ⟶ Y) (i : Y'.Elements) :
    (weightMap f i).app (op ⦋0⦌) (nerveEquiv.symm (Over.mk (𝟙 i))) =
      nerveEquiv.symm (Over.mk (𝟙 ((CategoryOfElements.map f).obj i))) := by
  refine ComposableArrows.ext₀ ?_
  change (Over.post (CategoryOfElements.map f)).obj (Over.mk (𝟙 i)) = _
  simp only [Over.post_obj, Over.mk_left, Over.mk_hom, CategoryTheory.Functor.map_id]
  rfl

/-- The vertices of the `n`-th simplex are the numbers from `0` to `n`. -/
theorem card_simplex_vertices (n : ℕ) : Nat.card (simplex.{u}.obj ⦋n⦌ _⦋0⦌) = n + 1 :=
  (Nat.card_congr (stdSimplex.obj₀Equiv (n := n))).trans (Nat.card_fin _)

/-- The `n`-simplices of `X` are the maps to `X` from the `n`-th simplex, each given by the value at
the generic simplex. -/
theorem existsUnique_simplex_hom (n : SimplexCategory) (X : SSet.{u + 1}) (σ : X.obj (op n)) :
    ∃! f : simplex.{u}.obj n ⟶ X, f.app (op n) (stdSimplex.objEquiv.symm (𝟙 n)) = σ :=
  ⟨yonedaEquiv.symm σ, yonedaEquiv.apply_symm_apply σ, fun _ h =>
    yonedaEquiv.injective (h.trans (yonedaEquiv.apply_symm_apply σ).symm)⟩

/-- The point is no simplex of another dimension. -/
theorem isEmpty_simplex_iso (n : ℕ) (hn : n ≠ 0) :
    IsEmpty (simplex.{u}.obj ⦋n⦌ ≅ simplex.{u}.obj ⦋0⦌) := by
  refine ⟨fun e => hn ?_⟩
  have h : Nat.card (simplex.{u}.obj ⦋n⦌ _⦋0⦌) = Nat.card (simplex.{u}.obj ⦋0⦌ _⦋0⦌) :=
    Nat.card_congr (e.app (op ⦋0⦌)).toEquiv
  rw [card_simplex_vertices, card_simplex_vertices] at h
  omega

end AlgebraicGeometry.AffineQCoh

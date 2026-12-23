/-
The Turaev–Viro theory of a category with any target, on the images of cylinders.
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs
import Canon.Lemmas.AlgebraicTopology.HQFT.HomIso
import Canon.Lemmas.FurtherTheory.DefectTQFT.UnitGrading
import Canon.Lemmas.FurtherTheory.TuraevViro.UnionColourings
import Canon.Other.Proofs.Lemmas.Category.Split.Semisimple

/-!
# The Turaev–Viro theory with a target, on the images of cylinders

A finite semisimple spherical category of non-zero dimension with direct sums has a Turaev–Viro
theory, whatever the target.  Up to isomorphism there is only one: the images of the state sums of
triangulated cylinders, on which cobordisms act by their state sums.

## Main results

* `DefectTQFT.exists_isTuraevViroTheory`: there is a Turaev–Viro theory.
* `DefectTQFT.IsTuraevViroTheory.nonempty_iso`: there is only one.
* `DefectTQFT.exists_range_stateSum_isTuraevViroTheory`: the theory on the images of cylinders.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat HQFT
open scoped Manifold TensorProduct

universe u w w' v' v₁ u₁

noncomputable section

namespace DefectTQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {n : ℕ} {S : Fin n → {Y : C // IsSimpleObject k Y}}

/-- One object of each simple class of a semisimple spherical category, the unit among them, is a
representative set for the grading by a trivial group. -/
theorem isRepresentativeSet_unitGrading (G : Type w') [Group G] [Subsingleton G]
    (hC : IsSemisimpleSpherical k C)
    (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
    (h1 : ∃ i, (S i : C) = 𝟙_ C) :
    (FurtherTheory.unitGrading C G).IsRepresentativeSet k (fun _ => n) fun _ i => (S i : C) := by
  have h : CategoryTheory.IsSplittingFamily k fun i => (S i : C) :=
    hC.isSplittingFamily (fun i => (S i).2) (fun i j hij => (hS _ (S i).2).unique ⟨Iso.refl _⟩ hij)
      fun Y hY => (hS Y hY).exists
  have h' : Canon.IsSplittingFamily k fun i => (S i : C) := by
    refine ⟨fun i j hij g => h.eq_zero_of_ne hij g, fun i f => ?_, h.id_ne_zero, fun Y => ?_⟩
    · exact (h.exists_smul_id_eq i f).imp fun _ h => h.symm
    · obtain ⟨m, a, ha⟩ := h.exists_sum_comp_eq_id Y
      rw [← ha]
      exact Submodule.sum_mem _ fun l _ => Submodule.subset_span ⟨_, _, _, rfl⟩
  refine ⟨fun _ => h1.choose.pos, h1, fun _ _ => trivial, fun _ i => (S i).2,
    fun p q hpq f => h.eq_zero_of_ne (fun e => hpq ?_) f, fun Y => ?_⟩
  · exact Sigma.ext (Subsingleton.elim _ _) (heq_of_eq e)
  · obtain ⟨m, s, b, hb, rfl⟩ := h'.exists_fin_bicone Y
    exact ⟨m, fun a => ⟨1, s a⟩, b, hb, ⟨Iso.refl _⟩⟩

/-- `C¹` triangulations of the two bases of a cobordism extend to the cobordism. -/
theorem exists_cobordismTriangulation (W : XCobordism.{u} X x 2) (T₀ : TriangulationB W.xBase₀.M)
    (T₁ : TriangulationB W.xBase₁.M) (h₀ : T₀.IsOfClass (𝓡 2) 1) (h₁ : T₁.IsOfClass (𝓡 2) 1) :
    ∃ F : CobordismTriangulation W T₀ T₁, F.T.IsOfClass (𝓡∂ 3) 1 := by
  obtain ⟨F⟩ := StateSum.nonempty_filling (W.map (ContinuousMap.const X PUnit.unit.{1}) rfl)
    ⟨T₀, h₀, fun _ => .refl _⟩ ⟨T₁, h₁, fun _ => .refl _⟩
  exact ⟨⟨F.T, F.sign, F.isFundamentalCycle, F.ι₀, F.ι₁, ⟨F.injective₀, F.lt₀, F.mem₀, F.apply₀⟩,
    ⟨F.injective₁, F.lt₁, F.mem₁, F.apply₁⟩⟩, F.isOfClass⟩

variable [IsAdditiveSpherical k C]

/-- A finite semisimple spherical category of non-zero dimension has a Turaev–Viro theory. -/
theorem exists_isTuraevViroTheory [HasFiniteBiproducts C] (hC : IsFiniteSemisimpleSpherical k C)
    (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
    (h1 : ∃ i, (S i : C) = 𝟙_ C)
    (hd : PivotalCategoryB.categoryDim k (fun i => (S i : C)) ≠ 0) :
    ∃ H : HQFT.{u} X x 2 k, IsTuraevViroTheory S H := by
  let G := FundamentalGroup.Concat PUnit.{1} PUnit.unit
  have hI := isRepresentativeSet_unitGrading G hC.1 hS h1
  have hγ : (FurtherTheory.unitGrading C G).IsGFusion k :=
    ⟨inferInstance, fun _ => trivial, inferInstance, _, _, hI⟩
  have hdim : ∀ (m : ℕ) (I : Fin m → C),
      (FurtherTheory.unitGrading C G).IsRepresentativeSimples k 1 I →
        ∑ i, _root_.StateSum.sphericalTrace k (I i) (𝟙 _) ^ 2 ≠ 0 := fun m I hI' => by
    rw [sum_sphericalTrace_sq_eq hI' (hI.isRepresentativeSimples 1)]
    simpa [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype,
      _root_.StateSum.sphericalTrace_id] using hd
  have L := transportLaws_ofFamily.{u} (MulEquiv.refl G) hγ _ _ hI.isRepresentativeSimples hdim
  obtain ⟨-, -, -, emb, hinj, hcyl, hτ, hact, htens, hunit⟩ :=
    L.isTuraevViroTheory_kernel (StateSum.unionLaws _ _) hdim
  let φ : C(X, PUnit.{1}) := ContinuousMap.const X PUnit.unit
  exact ⟨HQFT.pullback φ rfl (L.kernel (StateSum.unionLaws _ _)).theory, hC, hd, hS,
    fun M T hT => emb (M.map φ rfl) T hT, fun M T hT => hinj (M.map φ rfl) T hT,
    fun M T hT W Cy F hF => hcyl (M.map φ rfl) T hT (W.map φ rfl) (Cy.map φ rfl)
      ⟨F.T, F.sign, F.isFundamentalCycle, F.ι₀, F.ι₁, F.isSubtriangulation₀,
        F.isSubtriangulation₁⟩ hF,
    fun W T₀ T₁ h₀ h₁ F hF => hτ (W.map φ rfl) T₀ T₁ h₀ h₁
      ⟨F.T, F.sign, F.isFundamentalCycle, F.ι₀, F.ι₁, F.isSubtriangulation₀,
        F.isSubtriangulation₁⟩ hF,
    fun M N f T h h' => hact _ _ (f.map φ rfl) T h h',
    fun M N P D T T' U h h' hU i j hi hj a b c ha hb =>
      htens _ _ _ (D.map φ rfl) T T' U h h' hU i j hi hj a b c ha hb,
    fun M T hT hM => hunit (M.map φ rfl) T hT hM⟩

/-- A theory that is isomorphic to a Turaev–Viro theory is one. -/
theorem IsTuraevViroTheory.of_iso {H H' : HQFT.{u} X x 2 k} (h : IsTuraevViroTheory S H)
    (i : H ≅ H') : IsTuraevViroTheory S H' := by
  obtain ⟨hC, hd, hS, emb, hinj, hcyl, hτ, hact, htens, hunit⟩ := h
  let f : HQFT.Hom H' H := i.inv
  have hf : ∀ M, Function.Bijective (f.app M) := (HQFT.isIso_iff_bijective i.inv).1 inferInstance
  refine ⟨hC, hd, hS, fun M T hT => emb M T hT ∘ₗ f.app M, fun M T hT => (hinj M T hT).comp (hf M).1,
    fun M T hT W Cy F hF => ?_, fun W T₀ T₁ h₀ h₁ F hF y => ?_, fun M N g T h h' y => ?_,
    fun M N L D T T' U h h' hU i j hi hj a b c ha hb y z => ?_, fun M T hT hM y c => ?_⟩
  · rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (hf M).2)]
    exact hcyl M T hT W Cy F hF
  · exact (congrArg (emb _ T₁ h₁) (LinearMap.congr_fun (f.app_τ W) y)).trans
      (hτ W T₀ T₁ h₀ h₁ F hF _)
  · exact (congrArg (emb N _ h') (LinearMap.congr_fun (f.app_act g) y)).trans (hact M N g T h h' _)
  · refine Eq.trans ?_ (htens M N L D T T' U h h' hU i j hi hj a b c ha hb _ _)
    refine congrArg (fun v => emb L U hU v c) ((H.tensorIso D).eq_symm_apply.2 ?_)
    refine (LinearMap.congr_fun (f.app_tensor D) _).trans ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      TensorProduct.map_tmul]
  · exact (hunit M T hT hM _ c).trans (LinearMap.congr_fun (f.app_unit M hM) y)

/-- Triangulations of two surfaces give one of their disjoint union. -/
theorem exists_isSubtriangulation_disjointUnion {M N L : XManifold.{u} X x 2}
    (D : M.DisjointUnion N L) {T : TriangulationB M.M} {T' : TriangulationB N.M}
    (h : T.IsOfClass (𝓡 2) 1) (h' : T'.IsOfClass (𝓡 2) 1) :
    ∃ U : TriangulationB L.M, U.IsOfClass (𝓡 2) 1 ∧
      ∃ i j, IsSubtriangulation D.i T U i ∧ IsSubtriangulation D.j T' U j := by
  let φ : C(X, PUnit.{1}) := ContinuousMap.const X PUnit.unit
  let m : StateSum.Mark PUnit.unit (M.map φ rfl) := ⟨T, h, fun _ => .refl _⟩
  let m' : StateSum.Mark PUnit.unit (N.map φ rfl) := ⟨T', h', fun _ => .refl _⟩
  let D' := D.map φ rfl
  exact ⟨(m.union D' m').T, (m.union D' m').isOfClass, m.unionInl D' m', m.unionInr D' m',
    ⟨(m.strictMono_unionInl D' m').injective, fun _ _ h _ => m.strictMono_unionInl D' m' h,
      fun s hs => (m.mem_union_faces D' m').2 (Or.inl ⟨s, hs, rfl⟩),
      StateSum.unionTriangulation_apply_inl D' m m'⟩,
    ⟨(m.strictMono_unionInr D' m').injective, fun _ _ h _ => m.strictMono_unionInr D' m' h,
      fun s hs => (m.mem_union_faces D' m').2 (Or.inr ⟨s, hs, rfl⟩),
      StateSum.unionTriangulation_apply_inr D' m m'⟩⟩

/-- A colouring restricts to every subcomplex. -/
theorem IsSubtriangulation.exists_restricts {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : Y → Z} {T₀ : TriangulationB Y} {T : TriangulationB Z}
    {ι : Fin T₀.numVertices → Fin T.numVertices} (h : IsSubtriangulation f T₀ T ι)
    (c : SurfaceColouring S T) : ∃ a : SurfaceColouring S T₀, Restricts ι c a :=
  have hι : Lines.IsEnd ι T.complex.toPreAbstractSimplicialComplex
    T₀.complex.toPreAbstractSimplicialComplex := ⟨h.injective, h.lt, h.mem⟩
  ⟨FurtherTheory.restrictEnd hι c, (FurtherTheory.restricts_iff_restrictEnd_eq hι c _).2 rfl⟩

/-- Two Turaev–Viro theories of one family are isomorphic. -/
theorem IsTuraevViroTheory.nonempty_iso {H H' : HQFT.{u} X x 2 k} (h : IsTuraevViroTheory S H)
    (h' : IsTuraevViroTheory S H') : Nonempty (H ≅ H') := by
  obtain ⟨-, -, -, e, hinj, hcyl, hτ, hact, htens, hunit⟩ := h
  obtain ⟨-, -, -, e', hinj', hcyl', hτ', hact', htens', hunit'⟩ := h'
  have ex (M : XManifold.{u} X x 2) : ∃ T : TriangulationB M.M, T.IsOfClass (𝓡 2) 1 := by
    obtain ⟨m⟩ := StateSum.nonempty_mark (M.map (ContinuousMap.const X PUnit.unit.{1}) rfl)
    exact ⟨m.T, m.isOfClass⟩
  have hΦ (M : XManifold.{u} X x 2) : ∃ Φ : H.space M ≃ₗ[k] H'.space M,
      ∀ T hT y, e' M T hT (Φ y) = e M T hT y := by
    obtain ⟨T, hT⟩ := ex M
    have h₀ := hT.map_diffeomorph M.cylinderData.base₀.toDiffeomorph
    obtain ⟨F, hF⟩ := exists_cobordismTriangulation M.cylinderCobordism _ _ h₀
      (hT.map_diffeomorph M.cylinderData.base₁.toDiffeomorph)
    let Φ := (LinearEquiv.ofInjective _ (hinj M T hT)).trans ((LinearEquiv.ofEq _ _
      ((hcyl M T hT _ M.cylinderData F hF).trans (hcyl' M T hT _ M.cylinderData F hF).symm)).trans
        (LinearEquiv.ofInjective _ (hinj' M T hT)).symm)
    have hΦ (y) : e' M T hT (Φ y) = e M T hT y :=
      congrArg Subtype.val ((LinearEquiv.ofInjective _ (hinj' M T hT)).apply_symm_apply _)
    refine ⟨Φ, fun T' hT' y => ?_⟩
    have h₁ := hT'.map_diffeomorph M.cylinderData.base₁.toDiffeomorph
    obtain ⟨D, hD⟩ := exists_cobordismTriangulation M.cylinderCobordism _ _ h₀ h₁
    rw [← hact' M _ M.cylinderData.base₁ T' hT' h₁, ← hact M _ M.cylinderData.base₁ T' hT' h₁]
    refine (congrArg (e' _ _ h₁) (LinearMap.congr_fun (H'.τ_cylinder M.cylinderData) _).symm).trans
      (Eq.trans ?_ (congrArg (e _ _ h₁) (LinearMap.congr_fun (H.τ_cylinder M.cylinderData) y)))
    refine (hτ' _ _ _ h₀ h₁ D hD _).trans (Eq.trans (congrArg _ ?_) (hτ _ _ _ h₀ h₁ D hD _).symm)
    exact (hact' M _ M.cylinderData.base₀ T hT h₀ _).trans ((hΦ y).trans
      (hact M _ M.cylinderData.base₀ T hT h₀ _).symm)
  choose Φ hΦ using hΦ
  refine nonempty_iso_iff.2 ⟨({
    app := fun M => (Φ M).toLinearMap
    app_act := fun {M N} f => LinearMap.ext fun y => ?_
    app_tensor := fun {M N L} D => ?_
    app_unit := fun M hM => LinearMap.ext fun y => ?_
    app_τ := fun W => LinearMap.ext fun y => ?_ } : HQFT.Hom H H'), fun M => (Φ M).bijective⟩
  · obtain ⟨T, hT⟩ := ex M
    have hT' := hT.map_diffeomorph f.toDiffeomorph
    exact hinj' N _ hT' ((hΦ N _ _ _).trans ((hact M N f T hT _ y).trans
      ((hΦ M T hT y).symm.trans (hact' M N f T hT _ _).symm)))
  · obtain ⟨T, hT⟩ := ex M
    obtain ⟨T', hT'⟩ := ex N
    obtain ⟨U, hU, i, j, hi, hj⟩ := exists_isSubtriangulation_disjointUnion D hT hT'
    have key : (Φ L).toLinearMap ∘ₗ (H.tensorIso D).symm.toLinearMap =
        (H'.tensorIso D).symm.toLinearMap ∘ₗ
          TensorProduct.map (Φ M).toLinearMap (Φ N).toLinearMap :=
      TensorProduct.ext' fun a b => hinj' L U hU <| (hΦ L _ _ _).trans <| funext fun c => by
        obtain ⟨α, ha⟩ := hi.exists_restricts c
        obtain ⟨β, hb⟩ := hj.exists_restricts c
        refine (htens M N L D T T' U hT hT' hU i j hi hj _ _ c ha hb a b).trans ?_
        refine Eq.trans ?_ (htens' M N L D T T' U hT hT' hU i j hi hj _ _ c ha hb _ _).symm
        exact congrArg₂ (· * ·) (congrFun (hΦ M T hT a).symm _) (congrFun (hΦ N T' hT' b).symm _)
    exact LinearMap.ext fun y => by
      simpa using congrArg (H'.tensorIso D) (LinearMap.congr_fun key (H.tensorIso D y))
  · obtain ⟨T, hT⟩ := ex M
    let c : SurfaceColouring S T := ⟨fun e => (hM.false (T.vertex e.1.1)).elim,
      fun t => (hM.false (T.vertex t.1.1)).elim⟩
    exact (hunit' M T hT hM _ c).symm.trans ((congrFun (hΦ M T hT y) c).trans (hunit M T hT hM y c))
  · obtain ⟨T₀, hT₀⟩ := ex W.xBase₀
    obtain ⟨T₁, hT₁⟩ := ex W.xBase₁
    obtain ⟨F, hF⟩ := exists_cobordismTriangulation W T₀ T₁ hT₀ hT₁
    exact hinj' _ T₁ hT₁ ((hΦ _ _ _ _).trans ((hτ W T₀ T₁ hT₀ hT₁ F hF y).trans
      ((congrArg _ (hΦ _ T₀ hT₀ y).symm).trans (hτ' W T₀ T₁ hT₀ hT₁ F hF _).symm)))

/-- **The Turaev–Viro theory is the theory of the images of cylinders.**  Let `C` be a finite
semisimple spherical category with direct sums, of non-zero dimension, and let `S` have one object
of each simple class, the unit among them.  Every surface has a triangulation `T M`, and that has a
triangulated cylinder `F M`.  For each choice of these there is a theory whose space of `M` is the
image of the state sum of `F M`, on which every cobordism between `M` and `N` acts by its state sum,
whose products on disjoint unions are the products of functions, and the Turaev–Viro theories are
the theories isomorphic to it. -/
theorem exists_range_stateSum_isTuraevViroTheory [HasFiniteBiproducts C]
    (hC : IsFiniteSemisimpleSpherical k C)
    (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
    (h1 : ∃ i, (S i : C) = 𝟙_ C)
    (hd : PivotalCategoryB.categoryDim k (fun i => (S i : C)) ≠ 0) :
    (∀ M : XManifold.{u} X x 2, ∃ T : TriangulationB M.M, T.IsOfClass (𝓡 2) 1 ∧
      ∃ F : CobordismTriangulation M.cylinderCobordism
        (T.mapHomeomorph M.cylinderData.base₀.toDiffeomorph.toHomeomorph)
        (T.mapHomeomorph M.cylinderData.base₁.toDiffeomorph.toHomeomorph),
        F.T.IsOfClass (𝓡∂ 3) 1) ∧
    ∀ (T : ∀ M : XManifold.{u} X x 2, TriangulationB M.M)
      (F : ∀ M, CobordismTriangulation M.cylinderCobordism
        ((T M).mapHomeomorph M.cylinderData.base₀.toDiffeomorph.toHomeomorph)
        ((T M).mapHomeomorph M.cylinderData.base₁.toDiffeomorph.toHomeomorph)),
      (∀ M, (T M).IsOfClass (𝓡 2) 1) → (∀ M, (F M).T.IsOfClass (𝓡∂ 3) 1) →
      ∃ H : HQFT.{u} X x 2 k,
        (∃ e : ∀ M, H.space M ≃ₗ[k] LinearMap.range (Matrix.mulVecLin ((F M).stateSum S :
            Matrix (SurfaceColouring S (T M)) (SurfaceColouring S (T M)) k)),
          (∀ (M N : XManifold.{u} X x 2) (W : XCobordism.{u} X x 2) (f₀ : M.XHomeomorph W.xBase₀)
            (f₁ : N.XHomeomorph W.xBase₁) (D : CobordismTriangulation W
              ((T M).mapHomeomorph f₀.toDiffeomorph.toHomeomorph)
              ((T N).mapHomeomorph f₁.toDiffeomorph.toHomeomorph)), D.T.IsOfClass (𝓡∂ 3) 1 →
            ∀ y, (e N ((H.act f₁).symm (H.τ W (H.act f₀ y)))).1 =
              (D.stateSum S).mulVec (e M y).1) ∧
          (∀ M (hM : IsEmpty M.M) y c, (e M y).1 c = H.unitIso M hM y) ∧
          ∀ (M N L : XManifold.{u} X x 2) (D : M.DisjointUnion N L) i j,
            IsSubtriangulation D.i (T M) (T L) i → IsSubtriangulation D.j (T N) (T L) j →
            ∀ y z a b c, Restricts i c a → Restricts j c b →
              (e L ((H.tensorIso D).symm (y ⊗ₜ z))).1 c = (e M y).1 a * (e N z).1 b) ∧
        ∀ H' : HQFT.{u} X x 2 k, IsTuraevViroTheory S H' ↔ Nonempty (H ≅ H') := by
  refine ⟨fun M => ?_, fun T F hT hF => ?_⟩
  · obtain ⟨m⟩ := StateSum.nonempty_mark (M.map (ContinuousMap.const X PUnit.unit.{1}) rfl)
    exact ⟨m.T, m.isOfClass, exists_cobordismTriangulation _ _ _
      (m.isOfClass.map_diffeomorph M.cylinderData.base₀.toDiffeomorph)
      (m.isOfClass.map_diffeomorph M.cylinderData.base₁.toDiffeomorph)⟩
  obtain ⟨H, h⟩ := exists_isTuraevViroTheory (X := X) (x := x) hC hS h1 hd
  refine ⟨H, ?_, fun H' => ⟨h.nonempty_iso, fun ⟨i⟩ => h.of_iso i⟩⟩
  obtain ⟨-, -, -, emb, hinj, hcyl, hτ, hact, htens, hunit⟩ := h
  refine ⟨fun M => (LinearEquiv.ofInjective _ (hinj M (T M) (hT M))).trans
    (LinearEquiv.ofEq _ _ (hcyl M _ (hT M) _ M.cylinderData (F M) (hF M))),
    fun M N W f₀ f₁ D hD y => ?_, fun M hM y c => hunit M _ (hT M) hM y c,
    fun M N L D i j hi hj y z a b c ha hb =>
      htens M N L D _ _ _ (hT M) (hT N) (hT L) i j hi hj a b c ha hb y z⟩
  have h₁ := (hT N).map_diffeomorph f₁.toDiffeomorph
  have h₀ := (hT M).map_diffeomorph f₀.toDiffeomorph
  refine (hact N _ f₁ _ (hT N) h₁ _).symm.trans ?_
  rw [LinearEquiv.apply_symm_apply]
  exact (hτ W _ _ h₀ h₁ D hD _).trans (congrArg _ (hact M _ f₀ _ (hT M) h₀ y))

end DefectTQFT

end

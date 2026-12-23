import Canon.DefectTQFT.Orbifold.Proofs.Family.IsSum
import Canon.DefectTQFT.Orbifold.Proofs.Family.States
import Canon.DefectTQFT.Orbifold.Theory
import Canon.DefectTQFT.TuraevViro
import Canon.Lemmas.DefectTQFT.Orbifold.DecorationUnique
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.Existence
import Canon.Lemmas.DefectTQFT.TrivialRT.Functor.Kernel
import Canon.Lemmas.DefectTQFT.TuraevViro.SphericalFusion
import Canon.Lemmas.DefectTQFT.TuraevViro.Uniqueness

/-!
# The orbifold theory of a spherical fusion category is its Turaev–Viro theory

The space of a surface is embedded in the colourings of a triangulation by the embedding in the
space of the dual, that of this space in the colourings of the dual, and the comparison of the two
kinds of colourings.

* `DefectTQFT.isTuraevViroTQFT_of_comparison`
* `DefectTQFT.IsTuraevViroTQFT.nonempty_iso_of_isTuraevViroTQFT`: there is one such theory.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

noncomputable section

universe u v₁ u₁

namespace DefectTQFT

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] [TensorCat.IsSphericalFusion k C] {n : ℕ}
  {S : Fin n → C} {hS : ∀ i, IsSimpleObject k (S i)}
  {Z : DefectObj (_root_.trivialRTData k) ⥤ ModuleCat.{u} k} [Z.Braided] {A : OrbifoldDatum Z}

/-- An orbifold theory of the datum of a spherical fusion category is the Turaev–Viro theory when
the colourings of the triangulations and of their duals compare by maps `Φ` and `Ψ` with
`Φ ∘ Ψ = id` that carry the state sums to each other and are multiplicative. -/
theorem isTuraevViroTQFT_of_comparison [IsAlgClosed k]
    (hS_ne : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hS_all : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i))
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0)
    (hZ : Prebordism.IsTrivialRTTheory Z) {K : TransferMaps k} (hK : IsStateSumTransfer K)
    (hdec : ∀ {X Y : DefectObj (_root_.trivialRTData k)} (W : DefectBordism X Y)
      (μ : ObjectMarking X.complex) (ν : ObjectMarking Y.complex),
      Nonempty (DefectTQFT.Decoration W.complex W.inMap W.outMap μ ν))
    {Δ : A.toOrbifoldLabels.Decoration} {T : BordismB.TQFT 2 (ModuleCat.{u} k)}
    (hT : IsOrbifoldTheory A T)
    (Φ : ∀ {X : BordismB.ClosedOrientedManifold 2} (τ : OrderedTriangulation X),
      (ObjectColouring (Δ.obj τ).complex → k) →ₗ[k]
        (τ.Colouring k (fun i => (⟨S i, hS i⟩ : {Y : C // IsSimpleObject k Y})) → k))
    (Ψ : ∀ {X : BordismB.ClosedOrientedManifold 2} (τ : OrderedTriangulation X),
      (τ.Colouring k (fun i => (⟨S i, hS i⟩ : {Y : C // IsSimpleObject k Y})) → k) →ₗ[k]
        (ObjectColouring (Δ.obj τ).complex → k))
    (hΦΨ : ∀ {X : BordismB.ClosedOrientedManifold 2} (τ : OrderedTriangulation X) h,
      Φ τ (Ψ τ h) = h)
    (hM : ∀ {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
      {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
      (t : BordismTriangulation W τ₁ τ₂) (μ : ObjectMarking (Δ.obj τ₁).complex)
      (ν : ObjectMarking (Δ.obj τ₂).complex)
      (d : DefectTQFT.Decoration (Δ.bordism t).complex (Δ.bordism t).inMap
        (Δ.bordism t).outMap μ ν),
      d.stateSumMap = Ψ τ₂ ∘ₗ Matrix.mulVecLin
        (t.stateSum fun i => (⟨S i, hS i⟩ : {Y : C // IsSimpleObject k Y})) ∘ₗ Φ τ₁)
    (hempty : ∀ (τ : OrderedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold 2))) g c,
      (∀ col, g col = 1) → Φ τ g c = 1)
    (hmul : ∀ {X Y : BordismB.ClosedOrientedManifold 2} {τ₁ : OrderedTriangulation X}
      {τ₂ : OrderedTriangulation Y} {τ : OrderedTriangulation (X ⊗ Y)}
      (f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices)
      (f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices),
      τ.IsSum τ₁ τ₂ f₁ f₂ →
      Set.InjOn (sumBarycentre f₁ f₂) (Δ.obj τ₁ ⊗ Δ.obj τ₂).complex.vertices →
      (Δ.obj τ).complex = (Δ.obj τ₁ ⊗ Δ.obj τ₂).complex.map (sumBarycentre f₁ f₂) →
      ∀ (μ₁ : ObjectMarking (Δ.obj τ₁).complex) (μ₂ : ObjectMarking (Δ.obj τ₂).complex)
        (ν : ObjectMarking (Δ.obj τ).complex) (g : ObjectColouring (Δ.obj τ).complex → k)
        (g₁ : ObjectColouring (Δ.obj τ₁).complex → k)
        (g₂ : ObjectColouring (Δ.obj τ₂).complex → k),
        (∀ a b ρ c col', RestrictsToParts (Δ.obj τ₁) (Δ.obj τ₂) μ₁ μ₂ ρ a b c →
          AgreeAlong (sumBarycentre f₁ f₂) ρ c ν col' → g col' = g₁ a * g₂ b) →
        ∀ ca cb cc, Restricts f₁ cc ca → Restricts f₂ cc cb →
          Φ τ g cc = Φ τ₁ g₁ ca * Φ τ₂ g₂ cb) :
    IsTuraevViroTQFT (fun i => ⟨S i, hS i⟩) T := by
  obtain ⟨ιZ, hinjZ, hrangeZ, hmapZ, hεZ, hμZ⟩ := hZ
  obtain ⟨Δ', ιo, hιo, hfix, hmapo, hεo, hμo⟩ := hT
  obtain rfl := Subsingleton.elim Δ Δ'
  let := T.laxBraided
  -- the trivial theory acts by the transfer maps
  have hK' : ∀ (X Y : DefectObj (_root_.trivialRTData k)) (φ : X ⟶ Y) (μ : ObjectMarking X.complex)
      (ν : ObjectMarking Y.complex) (z : Z.obj X),
      ιZ Y ν ((Z.map φ).hom z) = K X Y φ μ ν (ιZ X μ z) := fun X Y φ μ ν z => by
    obtain ⟨W, rfl⟩ := Quotient.exists_rep φ
    obtain ⟨d⟩ := hdec W μ ν
    exact (hmapZ X Y μ ν W d z).trans (LinearMap.congr_fun (hK.map_eq X Y μ ν W d).symm _)
  let μτ := fun {X : BordismB.ClosedOrientedManifold 2} (τ : OrderedTriangulation X) =>
    Classical.choice (nonempty_objectMarking (Δ.obj τ))
  refine ⟨TensorCat.IsSphericalFusion.isFiniteSemisimpleSpherical k, hdim, fun Y hY => ?_,
    fun {X} τ => Φ τ ∘ₗ ιZ (Δ.obj τ) (μτ τ) ∘ₗ (ιo τ).hom, fun X τ => ?_,
    fun X τ W t hW => ?_, fun X Y W τ₁ τ₂ t y => ?_, fun τ c => ?_,
    fun X Y τ₁ τ₂ τ f₁ f₂ hsum a b c ha hb y z => ?_⟩
  · obtain ⟨i, hi⟩ := hS_all Y hY
    exact ⟨i, hi, fun j hj => hS_ne j i ⟨hj.some.symm ≪≫ hi.some⟩⟩
  · -- injective
    obtain ⟨W, hW⟩ := BordismB.Hom.exists_rep (𝟙 X)
    obtain ⟨t, -⟩ := exists_bordismTriangulation W τ τ
    obtain ⟨d⟩ := hdec (Δ.bordism t) (μτ τ) (μτ τ)
    refine (injective_iff_map_eq_zero _).2 fun y hy => (hιo W t hW).1 (hinjZ _ (μτ τ) ?_)
    rw [map_zero, map_zero]
    have h := congrArg (ιZ _ (μτ τ)) (LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (hfix W t hW)) y)
    refine h.symm.trans ((hmapZ _ _ _ _ _ d _).trans ?_)
    rw [hM t _ _ d]
    exact (congrArg (fun g => Ψ τ (Matrix.mulVecLin _ g)) hy).trans (by simp)
  · -- the image
    obtain ⟨d⟩ := hdec (Δ.bordism t) (μτ τ) (μτ τ)
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      refine ⟨Φ τ (ιZ _ (μτ τ) ((ιo τ).hom y)), ?_⟩
      have h := congrArg (ιZ _ (μτ τ)) (LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom (hfix W t hW)) y)
      refine Eq.trans ?_ (congrArg (Φ τ) h)
      erw [hmapZ _ _ _ _ _ d, hM t _ _ d, LinearMap.comp_apply, hΦΨ]
      rfl
    · rintro _ ⟨h, rfl⟩
      obtain ⟨V, hV⟩ := Quotient.exists_rep (𝟙 (Δ.obj τ))
      obtain ⟨e⟩ := hdec V (μτ τ) (μτ τ)
      obtain ⟨z, hz⟩ : K _ _ (𝟙 (Δ.obj τ)) (μτ τ) (μτ τ) (Ψ τ h) ∈
          LinearMap.range (ιZ (Δ.obj τ) (μτ τ)) := by
        rw [hrangeZ _ _ V e hV]
        refine ⟨Ψ τ h, ?_⟩
        rw [← hK.map_eq _ _ _ _ V e]
        exact congrArg (fun φ => K _ _ φ (μτ τ) (μτ τ) (Ψ τ h)) hV
      obtain ⟨y, hy⟩ : (Z.map (Δ.bordism t).toHom).hom z ∈ LinearMap.range (ιo τ).hom :=
        (hιo W t hW).2.ge ⟨z, rfl⟩
      refine ⟨y, ?_⟩
      have hd : d.stateSumMap (ιZ _ (μτ τ) z) = d.stateSumMap (Ψ τ h) := by
        rw [hz, ← hK.map_eq _ _ _ _ _ d, ← LinearMap.comp_apply,
          ← hK.map_comp, Category.id_comp]
      change Φ τ (ιZ _ (μτ τ) ((ιo τ).hom y)) = _
      rw [hy, hmapZ _ _ _ _ _ d, hd, hM t _ _ d]
      simp [hΦΨ]
  · -- bordisms
    obtain ⟨d⟩ := hdec (Δ.bordism t) (μτ τ₁) (μτ τ₂)
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hmapo t)) y
    refine (congrArg (fun z => Φ τ₂ (ιZ _ (μτ τ₂) z)) h).trans ?_
    change Φ τ₂ (ιZ _ (μτ τ₂) ((Z.map (Δ.bordism t).toHom).hom ((ιo τ₁).hom y))) = _
    rw [hmapZ _ _ _ _ _ d, hM t _ _ d]
    simp [hΦΨ]
  · -- the unit
    obtain ⟨hu, he⟩ := hεo τ
    refine hempty τ _ c fun col => ?_
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he) 1
    refine (congrArg (fun z => ιZ _ (μτ τ) z col) h).trans ?_
    have key : ∀ (M : DefectObj (_root_.trivialRTData k)) (hM : 𝟙_ (DefectObj _) = M)
        (m : ObjectMarking M.complex) (col : ObjectColouring M.complex),
        ιZ M m ((Z.map (eqToHom hM)).hom ((ε Z).hom 1)) col = 1 := by
      rintro M rfl m col
      rw [eqToHom_refl, CategoryTheory.Functor.map_id]
      exact hεZ m col
    exact key _ hu _ _
  · -- disjoint unions
    obtain ⟨hf, hN, he⟩ := hμo f₁ f₂ hsum
    refine hmul f₁ f₂ hsum hf hN (μτ τ₁) (μτ τ₂) (μτ τ) _ _ _ ?_ a b c ha hb
    intro a' b' ρ c' col' hρ hag
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he) (y ⊗ₜ z)
    refine (congrArg (fun w => ιZ _ (μτ τ) w col') h).trans ?_
    refine (congrFun (hK' _ _ (DefectObj.renameHom _ hf hN) ρ (μτ τ) _) col').trans ?_
    refine (hK.map_renameHom _ _ _ hf hN ρ (μτ τ) c' col' hag _).trans ?_
    refine (congrFun (hK' _ _ (𝟙 _) ρ ρ _) c').symm.trans ?_
    rw [CategoryTheory.Functor.map_id]
    exact hμZ _ _ _ _ ρ a' b' c' hρ _ _

omit [TensorCat.IsSphericalFusion k C] in
/-- Two Turaev–Viro theories of one family are monoidally isomorphic: all surfaces, bordisms and
disjoint unions are triangulated. -/
theorem IsTuraevViroTQFT.nonempty_iso_of_isTuraevViroTQFT
    {S' : Fin n → {Y : C // IsSimpleObject k Y}} {T T' : BordismB.TQFT 2 (ModuleCat.{u} k)}
    (hT : IsTuraevViroTQFT S' T) (hT' : IsTuraevViroTQFT S' T') : Nonempty (T ≅ T') :=
  hT.nonempty_iso hT' nonempty_orderedTriangulation
    (fun W τ₁ τ₂ => ⟨(exists_bordismTriangulation W τ₁ τ₂).choose⟩)
    fun _ _ => ⟨_, _, _, OrderedTriangulation.isSum_sum, OrderedTriangulation.isSum_sum.left_mem,
      OrderedTriangulation.isSum_sum.right_mem⟩

end DefectTQFT

end

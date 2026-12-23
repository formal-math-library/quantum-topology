import Canon.DefectTQFT.Orbifold.Proofs.Decorated.TensorData
import Canon.Lemmas.DefectTQFT.FamilyTheory

/-!
# The closed theory of a decoration

When the value of a defect theory on the decorated dual of a triangulated bordism depends only on
the class of the bordism and the triangulations of the ends, the family of a decoration gives a
closed theory which is its orbifold, with all the properties of the orbifold theorem.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

## Main results

* `DefectTQFT.exists_orbifoldTheory_of_decoration`
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

noncomputable section

namespace DefectTQFT

universe u w

/-- A product of two maps, read through two renumberings under a monoidal functor. -/
theorem map_comp_map_inv_comp {C : Type*} [Category C] [MonoidalCategory C] {E : Type*}
    [Category E] [MonoidalCategory E] (F : C ⥤ E) [F.Monoidal] {a b a' b' s s' : C}
    (p : a ⊗ b ≅ s) (c : a ⟶ a') (d : b ⟶ b') (q : a' ⊗ b' ⟶ s') :
    μ F a b ≫ F.map p.hom ≫ F.map (p.inv ≫ (c ⊗ₘ d) ≫ q) =
      (F.map c ⊗ₘ F.map d) ≫ μ F a' b' ≫ F.map q := by
  rw [← F.map_comp, Iso.hom_inv_id_assoc, F.map_comp, μ_natural_assoc]

/-- Bordisms on one complex between equal objects without vertices differ by the equality. -/
theorem DefectBordism.toHom_eq_comp_eqToHom {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D}
    (h : M = N) (B : DefectBordism M N) (B' : DefectBordism M M) (hc : B'.complex = B.complex)
    (hM : ∀ v, v ∉ M.complex.vertices) : B.toHom = B'.toHom ≫ eqToHom h := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact DefectBordism.toHom_eq_of_isoRelEnds (Prebordism.isoRelEnds_of_eqOn B.hasEnds hc
    (fun v hv => absurd hv (hM v)) fun v hv => absurd hv (hM v))

namespace OrbifoldLabels.Decoration

variable {m : ℕ} {D : DefectData.{u} (m + 1)} {A : OrbifoldLabels D} (Δ : A.Decoration)

/-- Between triangulations of the empty manifold the decorated dual of a bordism without points
is the equality of the duals. -/
theorem toHom_eq_eqToHom_of_isEmpty {τ τ' : OrderedTriangulation
      (𝟙_ (BordismB.ClosedOrientedManifold m))}
    {W : BordismB (𝟙_ (BordismB.ClosedOrientedManifold m))
      (𝟙_ (BordismB.ClosedOrientedManifold m))}
    [IsEmpty W.carrier] (t : BordismTriangulation W τ τ') :
    (Δ.bordism t).toHom = eqToHom ((Δ.unitObj_eq τ).symm.trans (Δ.unitObj_eq τ')) := by
  have : IsEmpty (𝟙_ (BordismB.ClosedOrientedManifold m)).carrier :=
    inferInstanceAs (IsEmpty (BordismB.ClosedOrientedManifold.empty m).carrier)
  obtain ⟨t', -⟩ := exists_bordismTriangulation W τ τ
  refine (DefectBordism.toHom_eq_comp_eqToHom _ (Δ.bordism t) (Δ.bordism t') ?_
    fun v hv => ?_).trans (by rw [Δ.toHom_eq_id_of_isEmpty t', Category.id_comp])
  · rw [Δ.bordism_complex, Δ.bordism_complex]
    exact (dualComplex_eq_empty A _ (isEmpty_fin_numVertices t'.toTriangulation)).trans
      (dualComplex_eq_empty A _ (isEmpty_fin_numVertices t.toTriangulation)).symm
  · rw [show (Δ.obj τ).complex = StratifiedComplex.empty D.Label 1 from (Δ.obj_complex τ).trans
      (dualComplex_eq_empty A _ (isEmpty_fin_numVertices τ.toTriangulation)),
      StratifiedComplex.vertices_empty] at hv
    exact hv

end OrbifoldLabels.Decoration

/-- **The closed theory of a decoration.** -/
theorem exists_orbifoldTheory_of_decoration {m : ℕ} {k : Type w} [Field k]
    {D : DefectData.{u} (m + 1)} {Z : DefectObj D ⥤ ModuleCat.{w} k} [Z.Braided]
    (A : OrbifoldDatum Z) (Δ : A.toOrbifoldLabels.Decoration)
    (hinv : ∀ {X Y : BordismB.ClosedOrientedManifold m} {W W' : BordismB X Y}
      {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
      (t : BordismTriangulation W τ₁ τ₂) (t' : BordismTriangulation W' τ₁ τ₂),
      @Eq (X ⟶ Y) (BordismB.Hom.mk W) (BordismB.Hom.mk W') →
        Z.map (Δ.bordism t).toHom = Z.map (Δ.bordism t').toHom) :
    ∃ T : BordismB.TQFT m (ModuleCat.{w} k),
      IsOrbifoldTheory A T ∧
      (∀ {X Y : BordismB.ClosedOrientedManifold m} (W : BordismB X Y)
        (τ₁ : OrderedTriangulation X) (τ₂ : OrderedTriangulation Y),
        Nonempty (BordismTriangulation W τ₁ τ₂)) ∧
      (∀ X : BordismB.ClosedOrientedManifold m, Nonempty (OrderedTriangulation X)) ∧
      (∀ {X Y : BordismB.ClosedOrientedManifold m} {W W' : BordismB X Y}
        {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
        (t : BordismTriangulation W τ₁ τ₂) (t' : BordismTriangulation W' τ₁ τ₂),
        @Eq (X ⟶ Y) (BordismB.Hom.mk W) (BordismB.Hom.mk W') →
          Z.map (Δ.bordism t).toHom = Z.map (Δ.bordism t').toHom) ∧
      (∀ {X : BordismB.ClosedOrientedManifold m} {W : BordismB X X} {τ : OrderedTriangulation X}
        (t : BordismTriangulation W τ τ), @Eq (X ⟶ X) (BordismB.Hom.mk W) (𝟙 X) →
          Z.map (Δ.bordism t).toHom ≫ Z.map (Δ.bordism t).toHom = Z.map (Δ.bordism t).toHom) ∧
      ∀ (W : BordismB (𝟙_ (BordismB.ClosedOrientedManifold m))
          (𝟙_ (BordismB.ClosedOrientedManifold m)))
        {τ₁ τ₂ : OrderedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold m))}
        (t : BordismTriangulation W τ₁ τ₂),
        letI := T.laxBraided
        letI := T.isIso_ε
        ∃ (h₁ : 𝟙_ (DefectObj D) = Δ.obj τ₁) (h₂ : 𝟙_ (DefectObj D) = Δ.obj τ₂),
          ε T.toFunctor ≫ T.map (BordismB.Hom.mk W) ≫ inv (ε T.toFunctor) =
            ε Z ≫ Z.map (eqToHom h₁ ≫ (Δ.bordism t).toHom ≫ eqToHom h₂.symm) ≫
              Functor.OplaxMonoidal.η Z := by
  have hZ : Δ.family.IsInvariant Z := by
    rintro X Y f t u φ φ' ⟨W, a, -, rfl, rfl⟩ ⟨W', a', -, he, rfl⟩
    exact hinv a a' he.symm
  obtain ⟨T, ι, h₁, h₂, h₃, h₄⟩ :=
    Δ.tensorData.exists_closedTheory hZ Δ.triangulates_braiding
  let := T.laxBraided
  let := T.isIso_ε
  -- the dual of a triangulated bordism has the value of one with full ends
  have hfull : ∀ {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
      {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
      (t : BordismTriangulation W τ₁ τ₂),
      ∃ φ, Δ.family.Triangulates (BordismB.Hom.mk W : X ⟶ Y) τ₁ τ₂ φ ∧
        Z.map (Δ.bordism t).toHom = Z.map φ := fun {X Y W τ₁ τ₂} t => by
    obtain ⟨b, hb⟩ := exists_bordismTriangulation W τ₁ τ₂
    exact ⟨_, ⟨W, b, hb, rfl, rfl⟩, hinv t b rfl⟩
  have hT : ∀ {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
      {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
      (t : BordismTriangulation W τ₁ τ₂),
      T.map (BordismB.Hom.mk W) ≫ ι τ₂ = ι τ₁ ≫ Z.map (Δ.bordism t).toHom := fun t => by
    obtain ⟨φ, hφ, e⟩ := hfull t
    exact (h₂ hφ).trans (congrArg (ι _ ≫ ·) e.symm)
  have hid : ∀ {X : BordismB.ClosedOrientedManifold m} {τ τ' : OrderedTriangulation X}
      {φ : Δ.obj τ ⟶ Δ.obj τ'}, Δ.family.Triangulates (𝟙 X) τ τ' φ → ι τ ≫ Z.map φ = ι τ' :=
    fun hφ => (h₂ hφ).symm.trans ((congrArg (· ≫ ι _) (T.map_id _)).trans (Category.id_comp _))
  -- the inclusion into the value on a triangulation of the empty manifold
  have hunit : ∀ τ : OrderedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold m)),
      ε T.toFunctor ≫ ι τ = ε Z ≫ Z.map (eqToHom (Δ.unitObj_eq τ)) := fun τ => by
    obtain ⟨a, ha⟩ := exists_bordismTriangulation
      (BordismB.cylinder (BordismB.ClosedOrientedManifold.empty m)) Δ.tensorData.unit τ
    have e := hid (X := 𝟙_ _) ⟨_, a, ha, rfl, Δ.toHom_eq_eqToHom_of_isEmpty a⟩
    refine (congrArg (ε T.toFunctor ≫ ·) e.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₃).trans ((Category.assoc _ _ _).trans ?_)))
    exact congrArg (ε Z ≫ ·) ((Z.map_comp _ _).symm.trans (congrArg Z.map
      (eqToHom_trans (Δ.unitObj_eq Δ.tensorData.unit) _)))
  refine ⟨T, ⟨Δ, fun τ => ι τ, ?_, ?_, hT, fun τ => ⟨Δ.unitObj_eq τ, hunit τ⟩, ?_⟩,
    fun W τ₁ τ₂ => ⟨(exists_bordismTriangulation W τ₁ τ₂).choose⟩, nonempty_orderedTriangulation,
    hinv, ?_, ?_⟩
  · intro X τ W t hW
    obtain ⟨φ, hφ, e⟩ := hfull t
    rw [e]
    exact (h₁ (hW ▸ hφ)).2
  · intro X τ τ' W t hW
    obtain ⟨φ, hφ, e⟩ := hfull t
    rw [e]
    exact hid (hW ▸ hφ)
  · intro X Y τ₁ τ₂ τ f₁ f₂ h
    obtain ⟨c, d, hc, hd, hcd⟩ := Δ.exists_triangulates_sumIso h
    obtain ⟨hi, hN⟩ := Δ.obj_complex_of_isSum h
    refine ⟨hi, hN, ?_⟩
    refine (congrArg (μ T.toFunctor X Y ≫ ·) (hid hcd).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h₄ τ₁ τ₂)).trans ?_))
    refine ((Category.assoc _ _ _).trans (congrArg ((ι τ₁ ⊗ₘ ι τ₂) ≫ ·)
      ((Category.assoc _ _ _).trans (map_comp_map_inv_comp Z (Δ.unionIso τ₁ τ₂) c d
        (Δ.sumIso h).hom)))).trans ((tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans ?_)
    exact congrArg (· ≫ _) (congrArg₂ (· ⊗ₘ ·) (hid hc) (hid hd))
  · intro X W τ t hW
    obtain ⟨φ, hφ, e⟩ := hfull t
    rw [e]
    exact (h₁ (hW ▸ hφ)).1
  · intro W τ₁ τ₂ t
    refine ⟨Δ.unitObj_eq τ₁, Δ.unitObj_eq τ₂, ?_⟩
    refine (conj_eq_of_sections (ε T.toFunctor) (hunit τ₁) (hunit τ₂)
      (η := Z.map (eqToHom (Δ.unitObj_eq τ₂).symm) ≫ Functor.OplaxMonoidal.η Z) ?_ (hT t)).trans ?_
    · rw [Category.assoc, ← Z.map_comp_assoc, eqToHom_trans, eqToHom_refl, Z.map_id,
        Category.id_comp, Functor.Monoidal.ε_η]
    · refine (Category.assoc _ _ _).trans ?_
      rw [Z.map_comp, Z.map_comp, Category.assoc, Category.assoc]
      rfl

end DefectTQFT

end

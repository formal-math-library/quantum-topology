/-
The orbifold of a theory over decorated manifolds with smooth strata.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.DualInvariance
import Canon.Lemmas.DefectTQFT.Examples.ConstantTheory
import Canon.Lemmas.DefectTQFT.FamilyTheory
import Canon.Lemmas.DefectTQFT.MarkedFamily
import Canon.Lemmas.DefectTQFT.Orbifold.Compatibility
import Canon.Lemmas.DefectTQFT.SmoothBord.Duals
import Canon.Lemmas.DefectTQFT.SmoothBord.EmptyDual
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.ExistsMove
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.LowerSpheres
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.Marks

/-!
# The orbifold of a theory over decorated manifolds with smooth strata

A defect theory may be defined on the piecewise linear category `DefectObj D` of decorated
complexes or on the category `DecoratedClosed F` of decorated topological manifolds with smooth
strata. The generalised orbifold of a theory on the second is a closed theory too, in every
dimension.

## Main results

* `DefectTQFT.DecoratedClosed.exists_orbifoldTheory`: the orbifold theory.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

noncomputable section

namespace DefectTQFT

universe u w

namespace OrbifoldLabels.Decoration

variable {m : ℕ} {D : DefectData.{u} (m + 1)} {F : (adjacencyLevel.{u} (m + 1)).Maps D.Label}
  {A : OrbifoldLabels D} {Δ : A.Decoration}

/-- Labels with a decoration are an orbifold datum of the constant theory. -/
theorem exists_orbifoldDatum (Δ : A.Decoration) :
    ∃ O : OrbifoldDatum (ConstantTheory.theory D ℚ), O.toOrbifoldLabels = A :=
  (exists_orbifoldDatum_iff _ A).2 ⟨Δ.hasLowerSpheres, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

variable {X Y : BordismB.ClosedOrientedManifold m} {W W' : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
  {t : BordismTriangulation W τ₁ τ₂} {t' : BordismTriangulation W' τ₁ τ₂}
  {S S' : DecoratedClosed F} {a : Triangulation (Δ.obj τ₁) S} {b : Triangulation (Δ.obj τ₂) S'}
  {g g' : S ⟶ S'} {C : Type*} [Category C] {Z : DecoratedClosed F ⥤ C}

/-- The value of a functor that is invariant under the moves depends only on the class of the
bordism and on the duals at its ends. -/
theorem map_eq_map (hΔ : Δ.HasSmoothStrata F) (hZ : A.IsMoveInvariant Z)
    (h : BordismB.Hom.mk W = BordismB.Hom.mk W') (hg : Triangulates a b (Δ.bordism t).toHom g)
    (hg' : Triangulates a b (Δ.bordism t').toHom g') : Z.map g = Z.map g' := by
  obtain ⟨O, rfl⟩ := Δ.exists_orbifoldDatum
  obtain ⟨e, -⟩ := Quotient.exact h
  rcases isEmpty_or_nonempty W.carrier with hW | hW
  · have : IsEmpty W'.carrier := e.symm.toEquiv.isEmpty
    exact congrArg Z.map (Δ.eq_of_isEmpty hg hg')
  obtain ⟨f, hf, hf'⟩ := O.exists_move Δ t
  obtain ⟨g₁, hg₁⟩ := hΔ.exists_of_move hf hg
  suffices ∀ φ, Relation.ReflTransGen O.toOrbifoldLabels.Move (Δ.bordism t).toHom φ →
      (∃ γ, Triangulates a b φ γ) ∧ ∀ γ, Triangulates a b φ γ → Z.map g = Z.map γ from
    (this _ (O.moves_bordism Δ t t' h)).2 g' hg'
  intro φ hφ
  induction hφ with
  | refl => exact ⟨⟨g, hg⟩, fun γ hγ => (hZ hf hg hg₁).trans (hZ hf' hg₁ hγ)⟩
  | tail _ hmove ih =>
    obtain ⟨⟨γ, hγ⟩, ih⟩ := ih
    exact ⟨hΔ.exists_of_move hmove hγ, fun γ' hγ' => (ih γ hγ).trans (hZ hmove hγ hγ')⟩

end OrbifoldLabels.Decoration

/-- **The generalised orbifold of a defect theory over manifolds with smooth strata is a closed
theory**, in every dimension `n = m + 1`. The defect theory `Z` is defined on the topological
manifolds with decorated smooth strata whose neighbourhoods `F` allows; the data `D` only name the
labels `A` and the complexes of the duals. Let `A` decorate the Poincaré duals of ordered
triangulations so that these duals have smooth strata with neighbourhoods that `F` allows, for given
duals at the ends of a bordism too, and let `Z` take the same value on duals with the same ends that
differ by an oriented Pachner move. Then there are a closed theory `T` and maps `ι` from its state
spaces to the values of `Z` on the decorated duals with smooth strata such that
* the value of `Z` on a dual of a triangulated bordism depends only on the class of the bordism and
  the duals at its ends;
* on a dual of a cylinder with one dual at both ends it is an idempotent, whose image is that of the
  injective map `ι`;
* `ι` carries the value of `T` on a bordism to that of `Z` on each of its duals, for a cylinder that
  is a change of the dual;
* `ι` respects the empty manifold and disjoint unions, in which the vertices are renumbered;
* the value of `T` on a closed manifold is that of `Z` on each of its duals. -/
theorem DecoratedClosed.exists_orbifoldTheory {m : ℕ} {k : Type w} [Field k]
    {D : DefectData.{u} (m + 1)} {F : (adjacencyLevel.{u} (m + 1)).Maps D.Label}
    (Z : DecoratedClosed F ⥤ ModuleCat.{w} k) [Z.Braided] {A : OrbifoldLabels D}
    (Δ : A.Decoration) (hΔ : Δ.HasSmoothStrata F) (hZ : A.IsMoveInvariant Z) :
    ∃ (T : BordismB.TQFT m (ModuleCat.{w} k))
      (ι : ∀ {X : BordismB.ClosedOrientedManifold m} {τ : OrderedTriangulation X}
        {S : DecoratedClosed F}, Triangulation (Δ.obj τ) S → (T.obj X ⟶ Z.obj S)),
      letI := T.laxBraided
      letI := T.isIso_ε
      (∀ {X Y : BordismB.ClosedOrientedManifold m} {W W' : BordismB X Y}
        {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
        {t : BordismTriangulation W τ₁ τ₂} {t' : BordismTriangulation W' τ₁ τ₂}
        {S S' : DecoratedClosed F} {a : Triangulation (Δ.obj τ₁) S}
        {b : Triangulation (Δ.obj τ₂) S'} {g g' : S ⟶ S'},
        @Eq (X ⟶ Y) (BordismB.Hom.mk W) (BordismB.Hom.mk W') →
        Triangulates a b (Δ.bordism t).toHom g → Triangulates a b (Δ.bordism t').toHom g' →
          Z.map g = Z.map g') ∧
      (∀ {X : BordismB.ClosedOrientedManifold m} {W : BordismB X X} {τ : OrderedTriangulation X}
        {t : BordismTriangulation W τ τ} {S : DecoratedClosed F} {a : Triangulation (Δ.obj τ) S}
        {g : S ⟶ S}, @Eq (X ⟶ X) (BordismB.Hom.mk W) (𝟙 X) →
        Triangulates a a (Δ.bordism t).toHom g → Z.map g ≫ Z.map g = Z.map g ∧
          Function.Injective (ι a).hom ∧
            LinearMap.range (ι a).hom = LinearMap.range (Z.map g).hom) ∧
      (∀ {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
        {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
        {t : BordismTriangulation W τ₁ τ₂} {S S' : DecoratedClosed F}
        {a : Triangulation (Δ.obj τ₁) S} {b : Triangulation (Δ.obj τ₂) S'} {g : S ⟶ S'},
        Triangulates a b (Δ.bordism t).toHom g →
          T.map (BordismB.Hom.mk W) ≫ ι b = ι a ≫ Z.map g) ∧
      (∀ {τ : OrderedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold m))}
        (a : Triangulation (Δ.obj τ) (𝟙_ (DecoratedClosed F))), ε T.toFunctor ≫ ι a = ε Z) ∧
      (∀ {X Y : BordismB.ClosedOrientedManifold m} {τ₁ : OrderedTriangulation X}
        {τ₂ : OrderedTriangulation Y} {τ : OrderedTriangulation (X ⊗ Y)}
        {f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
        {f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
        {S S' : DecoratedClosed F} (a : Triangulation (Δ.obj τ₁) S)
        (b : Triangulation (Δ.obj τ₂) S'), τ.IsSum τ₁ τ₂ f₁ f₂ →
        ∃ c : Triangulation (Δ.obj τ) (S ⊗ S'),
          (∀ x, StratifiedComplex.markPoint (sumBarycentre f₁ f₂)
            (Δ.obj τ₁ ⊗ Δ.obj τ₂).complex.vertexFinset ((a.tensor b).1.symm x).1 =
              (c.1.symm x).1) ∧
          μ T.toFunctor X Y ≫ ι c = (ι a ⊗ₘ ι b) ≫ μ Z S S') ∧
      ∀ {W : BordismB (𝟙_ (BordismB.ClosedOrientedManifold m)) (𝟙_ _)}
        {τ₁ τ₂ : OrderedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold m))}
        {t : BordismTriangulation W τ₁ τ₂} {a : Triangulation (Δ.obj τ₁) (𝟙_ (DecoratedClosed F))}
        {b : Triangulation (Δ.obj τ₂) (𝟙_ (DecoratedClosed F))}
        {g : 𝟙_ (DecoratedClosed F) ⟶ 𝟙_ (DecoratedClosed F)},
        Triangulates a b (Δ.bordism t).toHom g →
          ε T.toFunctor ≫ T.map (BordismB.Hom.mk W) ≫ inv (ε T.toFunctor) =
            ε Z ≫ Z.map g ≫ Functor.OplaxMonoidal.η Z := by
  have hM : Δ.family.IsMarked (triangulationMarking D F) :=
    { exists_mark := hΔ.exists_triangulation
      exists_rel := by
        rintro X Y f t t' φ ⟨W, T, -, rfl, rfl⟩ P Q a b
        exact hΔ.exists_triangulates T a b }
  have hinv : (TriangulationFamily.marked hM).IsInvariant Z := by
    rintro X Y f s s' g g' ⟨_, ⟨W, T, -, rfl, rfl⟩, h⟩ ⟨_, ⟨W', T', -, e, rfl⟩, h'⟩
    exact Δ.map_eq_map hΔ hZ e.symm h h'
  obtain ⟨T, ι, h₁, h₂, h₃, h₄⟩ :=
    (TriangulationFamily.TensorData.marked Δ.marks hM).exists_closedTheory hinv
      (TriangulationFamily.TensorData.marked_braiding Δ.marks hM Δ.triangulates_braiding)
  let := T.laxBraided
  let := T.isIso_ε
  -- every dual has the value of one with full ends
  have hfull : ∀ {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
      {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
      {t : BordismTriangulation W τ₁ τ₂} {S S' : DecoratedClosed F}
      {a : Triangulation (Δ.obj τ₁) S} {b : Triangulation (Δ.obj τ₂) S'} {g : S ⟶ S'},
      Triangulates a b (Δ.bordism t).toHom g → ∃ g',
        (TriangulationFamily.marked hM).Triangulates (BordismB.Hom.mk W : X ⟶ Y) ⟨τ₁, S, a⟩
          ⟨τ₂, S', b⟩ g' ∧ Z.map g = Z.map g' := by
    intro X Y W τ₁ τ₂ t S S' a b g hg
    obtain ⟨t', ht'⟩ := exists_bordismTriangulation W τ₁ τ₂
    obtain ⟨g', hg'⟩ := hΔ.exists_triangulates t' a b
    exact ⟨g', ⟨_, ⟨W, t', ht', rfl, rfl⟩, hg'⟩, Δ.map_eq_map hΔ hZ rfl hg hg'⟩
  have hbord : ∀ {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
      {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
      {t : BordismTriangulation W τ₁ τ₂} {S S' : DecoratedClosed F}
      {a : Triangulation (Δ.obj τ₁) S} {b : Triangulation (Δ.obj τ₂) S'} {g : S ⟶ S'},
      Triangulates a b (Δ.bordism t).toHom g →
        T.map (BordismB.Hom.mk W) ≫ ι ⟨τ₂, S', b⟩ = ι ⟨τ₁, S, a⟩ ≫ Z.map g := by
    intro X Y W τ₁ τ₂ t S S' a b g hg
    obtain ⟨g', hg', e⟩ := hfull hg
    exact (h₂ hg').trans (congrArg (ι _ ≫ ·) e.symm)
  have hid : ∀ {X : BordismB.ClosedOrientedManifold m} {τ τ' : OrderedTriangulation X}
      {S S' : DecoratedClosed F} {a : Triangulation (Δ.obj τ) S} {b : Triangulation (Δ.obj τ') S'}
      {φ : Δ.obj τ ⟶ Δ.obj τ'} {g : S ⟶ S'}, Δ.family.Triangulates (𝟙 X) τ τ' φ →
      Triangulates a b φ g → ι ⟨τ, S, a⟩ ≫ Z.map g = ι ⟨τ', S', b⟩ := by
    intro X τ τ' S S' a b φ g h h'
    exact (h₂ (t := ⟨τ, S, a⟩) (u := ⟨τ', S', b⟩) ⟨φ, h, h'⟩).symm.trans
      ((congrArg (· ≫ ι _) (T.map_id X)).trans (Category.id_comp _))
  have hunit : ∀ {τ : OrderedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold m))}
      (a : Triangulation (Δ.obj τ) (𝟙_ (DecoratedClosed F))),
      ε T.toFunctor ≫ ι ⟨τ, 𝟙_ _, a⟩ = ε Z := by
    intro τ a
    obtain ⟨t, ht⟩ := exists_bordismTriangulation
      (BordismB.cylinder (BordismB.ClosedOrientedManifold.empty m)) Δ.tensorData.unit τ
    obtain ⟨g, hg⟩ := hΔ.exists_triangulates t Δ.marks.unit a
    have hι := hid (X := 𝟙_ _) ⟨_, t, ht, rfl, rfl⟩ hg
    obtain ⟨B, hB, rfl⟩ := Triangulates.exists_isEmpty hg
    have : IsEmpty (DecoratedBord.cylinder (DecoratedClosed.empty F)).carrier :=
      ⟨fun x => isEmptyElim x.1⟩
    have e : Z.map B.toHom = 𝟙 _ := (congrArg Z.map (DecoratedBord.toHom_eq_of_isEmpty B
      (.cylinder (DecoratedClosed.empty F)))).trans (Z.map_id _)
    exact (congrArg (ε T.toFunctor ≫ ·) (hι.symm.trans ((congrArg (ι _ ≫ ·) e).trans
      (Category.comp_id _)))).trans (h₃.trans ((congrArg (ε Z ≫ ·) (Z.map_id _)).trans
        (Category.comp_id _)))
  refine ⟨T, fun {X τ S} a => ι ⟨τ, S, a⟩, fun h hg hg' => Δ.map_eq_map hΔ hZ h hg hg', ?_, hbord,
    hunit, ?_, ?_⟩
  · intro X W τ t S a g hW hg
    obtain ⟨g', hg', e⟩ := hfull hg
    rw [e]
    exact h₁ (hW ▸ hg')
  · intro X Y τ₁ τ₂ τ f₁ f₂ S S' a b h
    obtain ⟨φ, ψ, hφ, hψ, hφψ⟩ := Δ.exists_triangulates_sumIso h
    obtain ⟨g, hg⟩ := hM.exists_rel hφ a a
    obtain ⟨g', hg'⟩ := hM.exists_rel hψ b b
    have hc : ∃ c : Triangulation (Δ.obj τ) (S ⊗ S'), (∀ x, StratifiedComplex.markPoint _ _ _ = _) ∧
      Triangulates (a.tensor b) c (Δ.sumIso h).hom (𝟙 _) ∧ _ :=
      (a.tensor b).exists_renameIso _ _ _ _ _
    obtain ⟨c, hc, hc', -⟩ := hc
    refine ⟨c, hc, ?_⟩
    have e := hid hφψ (((Δ.marks.rel_tensor_inv a b).comp ((hg.tensor hg').comp hc') :))
    rw [Category.id_comp, Category.comp_id] at e
    refine (congrArg (μ T.toFunctor X Y ≫ ·) e.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (h₄ ⟨τ₁, S, a⟩ ⟨τ₂, S', b⟩)).trans ?_))
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((congrArg (· ≫ _)
      ((congrArg (μ Z S S' ≫ ·) (Z.map_id _)).trans (Category.comp_id _))).trans
        (μ_natural Z g g').symm))).trans ?_
    refine (tensorHom_comp_tensorHom_assoc _ _ _ _ _).trans ?_
    exact congrArg (· ≫ _) (congrArg₂ (· ⊗ₘ ·) (hid hφ hg) (hid hψ hg'))
  · intro W τ₁ τ₂ t a b g hg
    exact conj_eq_of_sections (ε T.toFunctor) (hunit a) (hunit b) (Functor.Monoidal.ε_η Z)
      (hbord hg)

end DefectTQFT

end

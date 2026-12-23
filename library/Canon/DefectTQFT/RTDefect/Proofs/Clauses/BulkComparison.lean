/-
The spaces of allowed surfaces with one region compared with the theory of that region.
-/
import Canon.DefectTQFT.RTDefect.Clauses
import Canon.DefectTQFT.RTDefect.Proofs.Classes.SingleClassSum
import Canon.DefectTQFT.RTDefect.Proofs.Classes.UnionLaws
import Canon.DefectTQFT.RTDefect.Proofs.Clauses.ExtendLaws
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.GraphIso
import Canon.Lemmas.FrobeniusSchur.Bantay

/-!
# Surfaces and bordisms with one region

Where only the region of a category occurs there is one class and no wall is drawn, so the space
of the surface is that of the unmarked surface in the theory of the representative of the class.
A family of isomorphisms along the ribbon equivalence carries it to the theory of the region.
This comparison is natural for bordisms with that region alone and respects disjoint unions and
empty surfaces.

## Main definitions and results

* `FieldTheoryResults.RTDefect.classGraphIso`: the theories of a region and of its representative.
* `FieldTheoryResults.RTDefect.bulkApp`: the comparison.
* `FieldTheoryResults.RTDefect.mixedMap_bulkApp`, `FieldTheoryResults.RTDefect.defectSumIso_bulkApp`,
  `FieldTheoryResults.RTDefect.defectEmptyIso_bulkApp`: its three laws.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DGGPR
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open DefectTQFT.RTDefect.DefectSurface
open LatticeConjectures.Skein (mapFigure)
open scoped Manifold ContDiff

noncomputable section

universe v

namespace FieldTheoryResults.RTDefect

section Assembly

variable {V : Type*} [Category V] {M₁ M₂ A₁ A₂ P₁ P₂ Q₁ Q₂ : V}

/-- Three commuting squares, the last one read backwards, give a commuting square. -/
theorem square_trans_trans_symm {a : M₁ ≅ A₁} {a' : M₂ ≅ A₂} {p : A₁ ≅ P₁} {p' : A₂ ≅ P₂}
    {φ : Q₁ ≅ P₁} {φ' : Q₂ ≅ P₂} {f : M₁ ⟶ M₂} {w : A₁ ⟶ A₂} {m' : P₁ ⟶ P₂} {m : Q₁ ⟶ Q₂}
    (ha : f ≫ a'.hom = a.hom ≫ w) (hp : w ≫ p'.hom = p.hom ≫ m')
    (hφ : m ≫ φ'.hom = φ.hom ≫ m') :
    f ≫ (a' ≪≫ p' ≪≫ φ'.symm).hom = (a ≪≫ p ≪≫ φ.symm).hom ≫ m := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% ha, reassoc_of% hp]
  congr 2
  rw [Iso.eq_inv_comp, ← reassoc_of% hφ, Iso.hom_inv_id, Category.comp_id]

/-- Squares for a sum, a renaming and the two identifications assemble to one for a sum. -/
theorem sum_trans_trans_symm [MonoidalCategory V] {MS MT AS AT PS PT QS QT MU AU PU QU : V}
    {aS : MS ≅ AS} {aT : MT ≅ AT} {pS : AS ≅ PS} {pT : AT ≅ PT} {φS : QS ≅ PS} {φT : QT ≅ PT}
    {aU : MU ≅ AU} {pU : AU ≅ PU} {φU : QU ≅ PU} {M₁ A₁ W : V} {aJ : M₁ ≅ A₁} {pJ : A₁ ⟶ PU}
    {s : MS ⊗ MT ⟶ M₁} {ρ : M₁ ⟶ MU} {rn : A₁ ⟶ AU} {c : AS ⊗ AT ⟶ A₁}
    {m : QS ⊗ QT ⟶ QU} {m' : PS ⊗ PT ⟶ PU} {j : QU ⟶ W} {μ : QS ⊗ QT ⟶ W}
    (hρ : ρ ≫ aU.hom = aJ.hom ≫ rn) (hr : rn ≫ pU.hom = pJ)
    (hs : s ≫ aJ.hom = (aS.hom ⊗ₘ aT.hom) ≫ c) (hc : c ≫ pJ = (pS.hom ⊗ₘ pT.hom) ≫ m')
    (hφ : m ≫ φU.hom = (φS.hom ⊗ₘ φT.hom) ≫ m') (hj : m ≫ j = μ) :
    (s ≫ ρ) ≫ (aU ≪≫ pU ≪≫ φU.symm).hom ≫ j =
      ((aS ≪≫ pS ≪≫ φS.symm).hom ⊗ₘ (aT ≪≫ pT ≪≫ φT.symm).hom) ≫ μ := by
  have hm : m' = (φS.inv ⊗ₘ φT.inv) ≫ m ≫ φU.hom := by
    rw [hφ, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id,
      Category.id_comp]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← tensorHom_comp_tensorHom]
  rw [reassoc_of% hρ, reassoc_of% hr, reassoc_of% hs, reassoc_of% hc, hm, ← hj]
  simp

end Assembly

variable {k : Type v} [Field k] [IsAlgClosed k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear k (C i)] [∀ i, BraidedCategory (C i)] [∀ i, RigidCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (hθ : ∀ i, IsModular k (θ i))
  {D : ι → k} (hD : ∀ i, D i ^ 2 = premodularDim k (θ i))
  (hg : ∀ i j, gaussSum k (θ i) 1 / D i = gaussSum k (θ j) 1 / D j)
  (Z : ∀ i, RTTheory k (θ i) (D i))

include hθ in
omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- The Gauss sum of a modular category over an algebraically closed field is not zero. -/
theorem gaussSum_ne_zero_of_isModular (i : ι) : gaussSum k (θ i) 1 ≠ 0 := fun h0 => by
  refine IsModular.premodularDim_ne_zero k (hθ i) ?_
  rw [← (hθ i).gaussSum_mul_gaussSum k, h0, zero_mul]

include hθ hD hg in
/-- A region and the representative of its class have theories that agree on graphs of triples. -/
theorem exists_classGraphIso (i : ι) :
    ∃ Φ : ∀ S : BordismB.ExtendedSurface,
        (Z i).obj (DecoratedSurface.ofExtended S) ≅
          (Z (classRep hθ i)).obj (DecoratedSurface.ofExtended S),
      (∀ (S T : BordismB.ExtendedSurface) (W : BordismB S.surface T.surface) (n : ℤ)
        (N : CobordismGraph (S := (DecoratedSurface.ofExtended S :
            DecoratedSurface (DefectTQFT.IsoGraph
              (equivFunctor (isRibbonEquivalent_classRep hθ i)))))
          (S' := DecoratedSurface.ofExtended T) W)
        (G : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface (C i)))
          (S' := DecoratedSurface.ofExtended T) W)
        (G' : CobordismGraph
          (S := (DecoratedSurface.ofExtended S : DecoratedSurface (C (classRep hθ i))))
          (S' := DecoratedSurface.ofExtended T) W),
        G.figure = mapFigure DefectTQFT.IsoGraph.fst N.figure →
        G'.figure = mapFigure DefectTQFT.IsoGraph.snd N.figure →
          (Z i).map (S := DecoratedSurface.ofExtended S) (T := DecoratedSurface.ofExtended T)
              ⟨W, G, n⟩ ≫ (Φ T).hom =
            (Φ S).hom ≫ (Z (classRep hθ i)).map (S := DecoratedSurface.ofExtended S)
              (T := DecoratedSurface.ofExtended T) ⟨W, G', n⟩) ∧
      (∀ (S T : BordismB.ExtendedSurface)
        (e : (DecoratedSurface.ofExtended S : DecoratedSurface (C i)).sum
          (DecoratedSurface.ofExtended T) = DecoratedSurface.ofExtended (S.sum T))
        (e' : (DecoratedSurface.ofExtended S : DecoratedSurface (C (classRep hθ i))).sum
          (DecoratedSurface.ofExtended T) = DecoratedSurface.ofExtended (S.sum T)),
        ((Z i).μ _ _).hom ≫ eqToHom (congrArg (Z i).obj e) ≫ (Φ (S.sum T)).hom =
          ((Φ S).hom ⊗ₘ (Φ T).hom) ≫ ((Z (classRep hθ i)).μ _ _).hom ≫
            eqToHom (congrArg (Z (classRep hθ i)).obj e')) ∧
      (Z i).unit.hom ≫ (Φ BordismB.ExtendedSurface.empty).hom =
        (Z (classRep hθ i)).unit.hom := by
  have e : D i = D (classRep hθ i) :=
    root_eq_of_isRibbonEquivalent hg (gaussSum_ne_zero_of_isModular hθ i)
      (isRibbonEquivalent_classRep hθ i)
  have hF := preservesTwist_equivFunctor (isRibbonEquivalent_classRep hθ i)
  generalize Z (classRep hθ i) = Z'
  generalize D (classRep hθ i) = d at e Z'
  subst e
  exact exists_graphIso (hθ i) (hD i) hF (Z i) Z'

/-- **The isomorphisms of the theories of a region and of its representative** on unmarked
surfaces. -/
def classGraphIso (i : ι) (S : BordismB.ExtendedSurface) :
    (Z i).obj (DecoratedSurface.ofExtended S) ≅
      (Z (classRep hθ i)).obj (DecoratedSurface.ofExtended S) :=
  (exists_classGraphIso hθ hD hg Z i).choose S

/-- They intertwine the two images of every graph of triples. -/
theorem map_comp_classGraphIso (i : ι) (S T : BordismB.ExtendedSurface)
    (W : BordismB S.surface T.surface) (n : ℤ)
    (N : CobordismGraph (S := (DecoratedSurface.ofExtended S :
        DecoratedSurface (DefectTQFT.IsoGraph
          (equivFunctor (isRibbonEquivalent_classRep hθ i)))))
      (S' := DecoratedSurface.ofExtended T) W)
    (G : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface (C i)))
      (S' := DecoratedSurface.ofExtended T) W)
    (G' : CobordismGraph
      (S := (DecoratedSurface.ofExtended S : DecoratedSurface (C (classRep hθ i))))
      (S' := DecoratedSurface.ofExtended T) W)
    (h : G.figure = mapFigure DefectTQFT.IsoGraph.fst N.figure)
    (h' : G'.figure = mapFigure DefectTQFT.IsoGraph.snd N.figure) :
    (Z i).map (S := DecoratedSurface.ofExtended S) (T := DecoratedSurface.ofExtended T) ⟨W, G, n⟩ ≫
        (classGraphIso hθ hD hg Z i T).hom =
      (classGraphIso hθ hD hg Z i S).hom ≫ (Z (classRep hθ i)).map
        (S := DecoratedSurface.ofExtended S) (T := DecoratedSurface.ofExtended T) ⟨W, G', n⟩ :=
  (exists_classGraphIso hθ hD hg Z i).choose_spec.1 S T W n N G G' h h'

/-- They respect disjoint unions. -/
theorem classGraphIso_sum (i : ι) (S T : BordismB.ExtendedSurface)
    (e : (DecoratedSurface.ofExtended S : DecoratedSurface (C i)).sum
      (DecoratedSurface.ofExtended T) = DecoratedSurface.ofExtended (S.sum T))
    (e' : (DecoratedSurface.ofExtended S : DecoratedSurface (C (classRep hθ i))).sum
      (DecoratedSurface.ofExtended T) = DecoratedSurface.ofExtended (S.sum T)) :
    ((Z i).μ _ _).hom ≫ eqToHom (congrArg (Z i).obj e) ≫
        (classGraphIso hθ hD hg Z i (S.sum T)).hom =
      ((classGraphIso hθ hD hg Z i S).hom ⊗ₘ (classGraphIso hθ hD hg Z i T).hom) ≫
        ((Z (classRep hθ i)).μ _ _).hom ≫
          eqToHom (congrArg (Z (classRep hθ i)).obj e') :=
  (exists_classGraphIso hθ hD hg Z i).choose_spec.2.1 S T e e'

/-- They respect the empty surface. -/
theorem unit_comp_classGraphIso (i : ι) :
    (Z i).unit.hom ≫ (classGraphIso hθ hD hg Z i BordismB.ExtendedSurface.empty).hom =
      (Z (classRep hθ i)).unit.hom :=
  (exists_classGraphIso hθ hD hg Z i).choose_spec.2.2

variable {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {S T U : DefectSurface (rtDefectData P E)} {i : ι}

omit [IsAlgClosed k] [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- The label of a region is allowed. -/
theorem allowedLabels_bulkLabel (i : ι) : allowedLabels P E ⟨3, bulkLabel P E i⟩ :=
  trivial

omit [IsAlgClosed k] [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- Where only one region occurs no circle is drawn. -/
theorem support_surfacePattern_eq_empty_of_isBulk (hS : S.IsBulk (bulkLabel P E i)) (r : ι) :
    (surfacePattern S (classColour hθ P E r)).support = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨y, A, hy, -⟩
  exact (by decide : (2 : Fin 4) ≠ 3) (congrArg Sigma.fst (hS _ _ hy))

omit [IsAlgClosed k] [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- Where only one region occurs no wall is drawn. -/
theorem support_roomPattern_eq_empty {M : DefectCobordism S T}
    (hM : ∀ s x, M.shape.complex.label s = some x → x = ⟨3, bulkLabel P E i⟩) (r : ι) :
    (roomPattern M (classColour hθ P E r)).support = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨y, A, hy, -⟩
  exact (by decide : (2 : Fin 4) ≠ 3)
    (congrArg Sigma.fst (hM _ _ ((labelAt_collaredSpace M _).symm.trans hy)))

omit [IsAlgClosed k] [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- A bordism with one region alone has the class of its category. -/
theorem cls_defectMixedBordism_eq (hS : UsesOnly (allowedLabels P E) S.shape.complex)
    (hT : UsesOnly (allowedLabels P E) T.shape.complex) {M : DefectCobordism S T}
    (hM : ∀ s x, M.shape.complex.label s = some x → x = ⟨3, bulkLabel P E i⟩)
    (qM : UsesOnly (allowedLabels P E) M.shape.complex) (z : M.toBordismB.carrier) :
    (defectMixedBordism hθ hS hT M qM).cls z = classRep hθ i := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1
    (mem_faces.1 ((bordismSpace M).symm (endCollapse M.toBordismB z)).2.2.2.1)
  have e := labelClass_labelAt_cobordism hθ qM hl
  rw [hM _ _ hl] at e
  exact (Option.some_injective _ e).symm

variable {val : ∀ r, WallValues (Z r)} {hne : ∀ r, HasStates (θ r)}
  (hv : ∀ r, IsWallValue (Z r) (val r)) (u : EmptyUnits val hne)

variable (i) in
/-- **The comparison on surfaces with one region.**  The space is that of the unmarked surface in
the theory of the representative, carried to the theory of the region. -/
def bulkApp (S : DefectSurface (rtDefectData P E)) (hS : S.IsBulk (bulkLabel P E i)) :
    mixedSpace val hne
        (defectMixedSurface hθ (usesOnly_of_isBulk (allowedLabels_bulkLabel i) hS)) ≅
      (Z i).obj (S.plain (C i)) :=
  singleClassIso hv u
      (surfaceClass_eq_of_isBulk hθ (usesOnly_of_isBulk (allowedLabels_bulkLabel i) hS) hS)
      (total_chosenLagrangians
        (surfaceClass_eq_of_isBulk hθ (usesOnly_of_isBulk (allowedLabels_bulkLabel i) hS) hS)) ≪≫
    (hv (classRep hθ i)).plainSpaceIso (hne (classRep hθ i))
      ((defectMixedSurface hθ (usesOnly_of_isBulk (allowedLabels_bulkLabel i) hS)).whole
        (classRep hθ i))
      (support_surfacePattern_eq_empty_of_isBulk hθ hS (classRep hθ i)) ≪≫
    (classGraphIso hθ hD hg Z i S.toExtendedSurface).symm

/-- **Naturality.**  A bordism with one region alone has the map of the bordism without ribbons
and with its weight. -/
theorem mixedMap_bulkApp {κ : k} (hw : IsWeightFactor val hne κ)
    (hS : S.IsBulk (bulkLabel P E i)) (hT : T.IsBulk (bulkLabel P E i))
    (M : DefectCobordism S T)
    (hM : ∀ s x, M.shape.complex.label s = some x → x = ⟨3, bulkLabel P E i⟩) :
    (∃ G : CobordismGraph (S := S.plain (C i)) (S' := T.plain (C i)) M.toBordismB,
      G.figure = (∅, ∅)) ∧
    ∀ G : CobordismGraph (S := S.plain (C i)) (S' := T.plain (C i)) M.toBordismB,
      G.figure = (∅, ∅) →
        mixedMap κ u (defectMixedBordism hθ (usesOnly_of_isBulk (allowedLabels_bulkLabel i) hS)
            (usesOnly_of_isBulk (allowedLabels_bulkLabel i) hT) M
            (usesOnly_of_eq_region (allowedLabels_bulkLabel i) hM)) ≫
            (bulkApp hθ hD hg Z i hv u T hT).hom =
          (bulkApp hθ hD hg Z i hv u S hS).hom ≫
            (Z i).map (S := S.plain (C i)) (T := T.plain (C i))
              ⟨M.toBordismB, G, M.weight⟩ := by
  refine ⟨⟨CobordismGraph.withoutRibbons rfl rfl _, CobordismGraph.figure_withoutRibbons _ _ _⟩,
    fun G hG => ?_⟩
  set qS := usesOnly_of_isBulk (allowedLabels_bulkLabel i) hS
  set qT := usesOnly_of_isBulk (allowedLabels_bulkLabel i) hT
  set qM := usesOnly_of_eq_region (allowedLabels_bulkLabel i) hM
  have hempty : ∀ {B B' : Type (v + 1)} [Category.{v} B] [Category.{v} B'] (R : B ⥤ B'),
      mapFigure R ((∅, ∅) : BordismFigure B M.toBordismB.carrier) = (∅, ∅) := fun R => by
    simp [mapFigure]
  have hN := CobordismGraph.figure_withoutRibbons
    (S := (DecoratedSurface.ofExtended S.toExtendedSurface : DecoratedSurface
      (DefectTQFT.IsoGraph (equivFunctor (isRibbonEquivalent_classRep hθ i)))))
    (S' := DecoratedSurface.ofExtended T.toExtendedSurface) rfl rfl M.toBordismB
  have h₁ := map_comp_classGraphIso hθ hD hg Z i S.toExtendedSurface T.toExtendedSurface
    M.toBordismB M.weight (CobordismGraph.withoutRibbons rfl rfl _) G
    (CobordismGraph.withoutRibbons rfl rfl _)
    (hG.trans ((hempty _).symm.trans (congrArg (mapFigure _) hN.symm)))
    ((CobordismGraph.figure_withoutRibbons _ _ _).trans ((hempty _).symm.trans
      (congrArg (mapFigure _) hN.symm)))
  have h₂ := mixedMap_singleClassIso hv u hw (defectMixedBordism hθ qS qT M qM)
    (cls_defectMixedBordism_eq hθ qS qT hM qM)
    (total_chosenLagrangians (surfaceClass_eq_of_isBulk hθ qS hS))
    (total_chosenLagrangians (surfaceClass_eq_of_isBulk hθ qT hT))
  have h₃ := (hv (classRep hθ i)).wallMap_plainSpaceIso (hne (classRep hθ i))
    (X := (defectMixedSurface hθ qS).whole (classRep hθ i))
    (Y := (defectMixedSurface hθ qT).whole (classRep hθ i))
    M.toExtendedBordismB (roomPattern M (classColour hθ P E (classRep hθ i)))
    ((defectMixedBordism hθ qS qT M qM).isWallBordism (classRep hθ i))
    (support_roomPattern_eq_empty hθ hM (classRep hθ i))
    (support_surfacePattern_eq_empty_of_isBulk hθ hS (classRep hθ i))
    (support_surfacePattern_eq_empty_of_isBulk hθ hT (classRep hθ i))
    (CobordismGraph.withoutRibbons rfl rfl _) (CobordismGraph.figure_withoutRibbons _ _ _)
  exact square_trans_trans_symm h₂ h₃ h₁

/-- **Disjoint unions** go to the isomorphisms of the theory. -/
theorem defectSumIso_bulkApp {κ : k} (hκ : κ ≠ 0) (hw : IsWeightFactor val hne κ)
    (hu : u.IsMultiplicative hv) (h : IsSum S T U) (hS : S.IsBulk (bulkLabel P E i))
    (hT : T.IsBulk (bulkLabel P E i)) (hU : U.IsBulk (bulkLabel P E i))
    (e : U.plain (C i) = (S.plain (C i)).sum (T.plain (C i))) :
    (defectSumIso hθ h (usesOnly_of_isBulk (allowedLabels_bulkLabel i) hS)
        (usesOnly_of_isBulk (allowedLabels_bulkLabel i) hT)
        (usesOnly_of_isBulk (allowedLabels_bulkLabel i) hU) hv hκ hw u).hom ≫
      (bulkApp hθ hD hg Z i hv u U hU).hom ≫ eqToHom (congrArg (Z i).obj e) =
    ((bulkApp hθ hD hg Z i hv u S hS).hom ⊗ₘ (bulkApp hθ hD hg Z i hv u T hT).hom) ≫
      ((Z i).μ (S.plain (C i)) (T.plain (C i))).hom := by
  set qS := usesOnly_of_isBulk (allowedLabels_bulkLabel i) hS
  set qT := usesOnly_of_isBulk (allowedLabels_bulkLabel i) hT
  have hg₁ := unionIso_inl hθ h qS qT (usesOnly_of_isBulk (allowedLabels_bulkLabel i) hU)
  have hg₂ := unionIso_inr hθ h qS qT (usesOnly_of_isBulk (allowedLabels_bulkLabel i) hU)
  simp only [defectSumIso, Iso.trans_hom, mixedRenameIso]
  generalize unionIso hθ h qS qT (usesOnly_of_isBulk (allowedLabels_bulkLabel i) hU) = g
    at hg₁ hg₂ ⊢
  obtain ⟨T₁, v₁, h₁, rfl, hcl, hcr⟩ := h
  have hl := surfaceSpace_evenPoint (h₁ := h₁) hcl
  have hr := surfaceSpace_oddPoint (h₁ := h₁) hcr
  have hid : ∀ x, g.toDiffeomorph x = x := by
    rintro (x | x)
    · obtain ⟨a, rfl⟩ := (surfaceSpace S).surjective x
      exact (hg₁ a _ rfl).trans (hl a)
    · obtain ⟨a, rfl⟩ := (surfaceSpace T).surjective x
      exact (hg₂ a _ rfl).trans (hr a)
  have hcS := surfaceClass_eq_of_isBulk hθ qS hS
  have hcT := surfaceClass_eq_of_isBulk hθ qT hT
  have hsum : (((defectMixedSurface hθ qS).sum (defectMixedSurface hθ qT)).pattern
      (classRep hθ i)).support = ∅ := by
    show Sum.inl '' _ ∪ Sum.inr '' _ = ∅
    rw [show ((defectMixedSurface hθ qS).pattern (classRep hθ i)).support = ∅ from
        support_surfacePattern_eq_empty_of_isBulk hθ hS _,
      show ((defectMixedSurface hθ qT).pattern (classRep hθ i)).support = ∅ from
        support_surfacePattern_eq_empty_of_isBulk hθ hT _, image_empty, image_empty, Set.union_self]
  have e' : (DecoratedSurface.ofExtended S.toExtendedSurface :
      DecoratedSurface (C (classRep hθ i))).sum (DecoratedSurface.ofExtended T.toExtendedSurface) =
        DecoratedSurface.ofExtended (S.toExtendedSurface.sum T.toExtendedSurface) :=
    DefectTQFT.RT.Recolour.ofExtended_sum _ _
  have hcU := surfaceClass_eq_of_isBulk hθ (usesOnly_of_isBulk (allowedLabels_bulkLabel i) hU) hU
  have h₁ := mixedRename_singleClassIso hv u hw g (MixedSurface.cls_sum_eq hcS hcT) hcU
    (MixedSurface.total_sum_eq (total_chosenLagrangians hcS) (total_chosenLagrangians hcT))
    (total_chosenLagrangians hcU)
  have h₂ := (hv (classRep hθ i)).renameMap_plainSpaceIso (hne (classRep hθ i))
    (g.circles (classRep hθ i)) hid hsum
    (support_surfacePattern_eq_empty_of_isBulk hθ hU (classRep hθ i))
  have h₃ := mixedSumIso_singleClassIso (X := defectMixedSurface hθ qS)
    (Y := defectMixedSurface hθ qT) hv u hu hcS hcT (total_chosenLagrangians hcS)
    (total_chosenLagrangians hcT)
  have h₄ := (hv (classRep hθ i)).circleSpaceSum_plainSpaceIso (hne (classRep hθ i))
    (X := (defectMixedSurface hθ qS).whole (classRep hθ i))
    (Y := (defectMixedSurface hθ qT).whole (classRep hθ i))
    (support_surfacePattern_eq_empty_of_isBulk hθ hS _)
    (support_surfacePattern_eq_empty_of_isBulk hθ hT _) hsum e'
  have h₅ := classGraphIso_sum hθ hD hg Z i S.toExtendedSurface T.toExtendedSurface e.symm e'
  exact sum_trans_trans_symm (m := ((Z i).μ _ _).hom ≫ eqToHom (congrArg (Z i).obj e.symm))
    h₁ h₂ h₃ h₄ ((Category.assoc _ _ _).trans h₅)
    ((Category.assoc _ _ _).trans ((congrArg (((Z i).μ (S.plain (C i)) (T.plain (C i))).hom ≫ ·)
      ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans (Category.comp_id _)))

/-- **Empty surfaces** go to the unit of the theory. -/
theorem defectEmptyIso_bulkApp (h : IsEmptySurface U) (hU : U.IsBulk (bulkLabel P E i))
    (e : U.plain (C i) = DecoratedSurface.empty) :
    (defectEmptyIso hθ val hne h (usesOnly_of_isBulk (allowedLabels_bulkLabel i) hU)).hom ≫
        (bulkApp hθ hD hg Z i hv (emptyUnits hv hne) U hU).hom ≫
          eqToHom (congrArg (Z i).obj e) =
      (Z i).unit.hom := by
  have aux : ∀ (X : BordismB.ExtendedSurface) (hX : IsEmpty X.surface.carrier),
      X = BordismB.ExtendedSurface.empty →
      ∀ e : (DecoratedSurface.ofExtended X : DecoratedSurface (C i)) = DecoratedSurface.empty,
      (emptyIso (Z (classRep hθ i)) (DecoratedSurface.ofExtended X) hX).inv ≫
          (classGraphIso hθ hD hg Z i X).inv ≫ eqToHom (congrArg (Z i).obj e) =
        (Z i).unit.hom := by
    intro X hX hXe e
    subst hXe
    have : IsEmpty (DecoratedSurface.ofExtended (C := C (classRep hθ i))
        BordismB.ExtendedSurface.empty).surface.carrier := hX
    have h0 : (emptyIso (Z (classRep hθ i))
        (DecoratedSurface.ofExtended BordismB.ExtendedSurface.empty) hX).inv =
          (Z (classRep hθ i)).unit.hom :=
      (congrArg ((Z (classRep hθ i)).unit.hom ≫ ·) (map_ofIsEmpty_self (Z (classRep hθ i))
        DecoratedSurface.empty)).trans (Category.comp_id _)
    rw [h0, ← unit_comp_classGraphIso hθ hD hg Z i]
    exact (Category.assoc _ _ _).trans ((congrArg ((Z i).unit.hom ≫ ·)
      (Iso.hom_inv_id_assoc _ _)).trans (Category.comp_id _))
  have hc := surfaceClass_eq_of_isBulk hθ (usesOnly_of_isBulk (allowedLabels_bulkLabel i) hU) hU
  have hh := mixedEmptyIso_singleClassIso hv (hne := hne)
    (X := defectMixedSurface hθ (usesOnly_of_isBulk (allowedLabels_bulkLabel i) hU))
    (isEmpty_of_isEmptySurface h) hc (total_chosenLagrangians hc)
    (support_surfacePattern_eq_empty_of_isBulk hθ hU (classRep hθ i))
  simp only [bulkApp, Iso.trans_hom, Category.assoc]
  exact ((reassoc_of% hh) _).trans (aux _ (isEmpty_of_isEmptySurface h) h e)

end FieldTheoryResults.RTDefect

end

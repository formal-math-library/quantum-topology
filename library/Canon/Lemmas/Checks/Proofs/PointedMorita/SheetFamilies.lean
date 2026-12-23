import Canon.Lemmas.Checks.PointedMorita.OpenLifts
import Canon.Lemmas.Checks.PointedMorita.Proofs.UnionSquares
import Canon.Lemmas.Checks.Proofs.FactorizationHomology.FactorizationUnions
import Canon.Lemmas.Checks.Proofs.PointedMorita.FlagAlgebras
import Canon.Lemmas.Checks.Proofs.PointedMorita.Sheets
import Canon.Lemmas.InfinityCat.LocalizationProducts

/-!
# Factorization algebras on several copies of Euclidean space

A locally constant factorization algebra on `r` copies of `ℝⁿ` is an `r`-tuple of algebras with all
their tensor products: it has a value for every map from the set of copies to a finite set and every
algebra shape, and the maps that join the copies go to coCartesian edges.

## Main results

* `InfinityCat.IsPointedObjects.exists_family_of_sheets`
-/

universe u

open CategoryTheory SSet Simplicial TopologicalSpace MonoidalCategory Opposite HigherCat
open CartesianMonoidalCategory Limits Checks.PointedMorita FactorizationHomology

noncomputable section

namespace InfinityCat

/-- A functor into an inner fibration over the nerve of a category.  In a square that goes to one
with coCartesian sides, if the morphism between the sources goes to an equivalence, so does the
morphism between the targets, if it lies over an isomorphism. -/
theorem isInvertibleEdge_app_of_square {D I : Type u} [Category.{0} D] [Category.{0} I]
    {V : SSet.{u}} {p : V ⟶ nerve I} (hp : InnerFibration p) (A : nerve D ⟶ V) {a b a' b' : D}
    {f : a ⟶ b} {u : a ⟶ a'} {v : b ⟶ b'} {g : a' ⟶ b'} (w : u ≫ g = f ≫ v)
    (hf : V.IsInvertibleEdge (A.app _ (ComposableArrows.mk₁ f)))
    (hu : IsCoCartesianEdge p (A.app _ (ComposableArrows.mk₁ u)))
    (hv : IsCoCartesianEdge p (A.app _ (ComposableArrows.mk₁ v)))
    (hg : (nerve I).IsInvertibleEdge (p.app _ (A.app _ (ComposableArrows.mk₁ g)))) :
    V.IsInvertibleEdge (A.app _ (ComposableArrows.mk₁ g)) := by
  have := hp
  have : Quasicategory V := quasicategory_of_innerFibration p
  have d₀ {U V' W : D} (f : U ⟶ V') (g : V' ⟶ W) :
      V.δ 0 (A.app (op ⦋2⦌) (ComposableArrows.mk₂ f g)) =
        A.app (op ⦋1⦌) (ComposableArrows.mk₁ g) :=
    (δ_naturality_apply A (n := 1) 0 _).symm.trans (congrArg (A.app _) (nerve.δ₀_mk₂_eq _ _))
  have d₁ {U V' W : D} (f : U ⟶ V') (g : V' ⟶ W) :
      V.δ 1 (A.app (op ⦋2⦌) (ComposableArrows.mk₂ f g)) =
        A.app (op ⦋1⦌) (ComposableArrows.mk₁ (f ≫ g)) :=
    (δ_naturality_apply A (n := 1) 1 _).symm.trans (congrArg (A.app _) (nerve.δ₁_mk₂_eq _ _))
  have d₂ {U V' W : D} (f : U ⟶ V') (g : V' ⟶ W) :
      V.δ 2 (A.app (op ⦋2⦌) (ComposableArrows.mk₂ f g)) =
        A.app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    (δ_naturality_apply A (n := 1) 2 _).symm.trans (congrArg (A.app _) (nerve.δ₂_mk₂_eq _ _))
  have hf' : IsCoCartesianEdge p (A.app _ (ComposableArrows.mk₁ f)) :=
    isCoCartesianEdge_of_isInvertibleEdge hp (Edge.mk' _) hf
  have hfv := IsCoCartesianEdge.long_of_triangle hp (A.app _ (ComposableArrows.mk₂ f v))
    ((d₂ f v).symm ▸ hf') ((d₀ f v).symm ▸ hv)
  have hs := IsCoCartesianEdge.second_of_triangle hp
    (A.app _ (ComposableArrows.mk₂ u g)) ((d₂ u _).symm ▸ hu)
      ((d₁ u _).symm ▸ w ▸ d₁ f v ▸ hfv)
  rw [d₀] at hs
  exact hs.isInvertibleEdge_of_base hp (Edge.mk' _) hg

/-- The value of a functor of two variables at a pair of morphisms, as an edge. -/
theorem nerveMap_app_nerveProd {A B D : Type u} [Category.{0} A] [Category.{0} B] [Category.{0} D]
    (F : A × B ⥤ D) {a a' : A} (f : a ⟶ a') {b b' : B} (g : b ⟶ b') :
    (nerveMap F).app (op ⦋1⦌) ((nerveProd A B).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f, ComposableArrows.mk₁ g)) =
        ComposableArrows.mk₁ (F.map (X := (a, b)) (Y := (a', b')) (f, g)) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end InfinityCat

namespace FactorizationHomology

open InfinityCat FlagGrid

variable {n r : ℕ}

/-- The functor that sends a map from the set of copies of `ℝⁿ` and a grid of boxes in `ℝⁿ` to the
family of the copies of the boxes. -/
abbrev gridSheets (n r : ℕ) :
    Under (FinPtd.of.{u} r) × CubeFlagGrid.{u} n 0 ⥤ OpenFam (Fin r × ULift.{u} (Fin n → ℝ)) :=
  (𝟭 _).prod toFam ⋙ sheets _ r

/-- One copy of an open subset is homeomorphic to it. -/
def sheetsOpenHomeomorph {Y : Type u} [TopologicalSpace Y] (i : Fin r) (U : Opens Y) :
    sheetsOpen (some : Fin r → _) i U ≃ₜ U where
  toFun x := ⟨x.1.2, x.2.2⟩
  invFun y := ⟨(i, y.1), rfl, y.2⟩
  left_inv x := Subtype.ext (Prod.ext (Option.some_injective _ x.2.1).symm rfl)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  {H : nerve (OpenFam (Fin r × ULift.{u} (Fin n → ℝ))) ⟶ C.total}

/-- A factorization algebra sends the maps that join the copies to coCartesian edges. -/
theorem isCoCartesianEdge_gridSheets (hH : IsFactorizationAlgebra C H)
    {φ φ' : Under (FinPtd.of.{u} r)} (e : φ ⟶ φ') (g : CubeFlagGrid.{u} n 0) :
    IsCoCartesianEdge C.proj (H.app _ (ComposableArrows.mk₁
      ((gridSheets n r).map (X := (φ, g)) (Y := (φ', g)) (e, 𝟙 g)))) :=
  Checks.FactorizationUnions.isCoCartesianEdge_app_of_unions hH _ (exists_mem_sheets _
    fun b _ hp => ⟨b, congrFun (congrArg Subtype.val (toFam.map_id g)) b, hp⟩)

/-- The boxes of a flag grid are homeomorphic to `ℝⁿ`. -/
theorem nonempty_box_homeomorph (g : CubeFlagGrid.{u} n 0) (c) :
    Nonempty (g.box c ≃ₜ (Fin n → ℝ)) := by
  have h (d : Fin n) : g.lo d (c d) < g.hi d (c d) := g.lo_lt_hi d (c d)
  have e : g.box c = (RnBox.ofEnds _ _ h).openSet := Opens.ext (Set.ext fun x => by
    rw [SetLike.mem_coe, SetLike.mem_coe, RnBox.mem_openSet, RnBox.mem_set, RnBox.lo_ofEnds,
      RnBox.hi_ofEnds]
    exact Set.mem_univ_pi)
  rw [e]
  exact RnBox.nonempty_openSet_homeomorph _

/-- A morphism that enlarges the boxes is a bijection of the boxes. -/
theorem exists_equiv_of_enlarges {g g' : CubeFlagGrid.{u} n 0} {f : g ⟶ g'} (hf : Enlarges f) :
    ∃ e : Fin (toFam.obj g).card ≃ Fin (toFam.obj g').card,
      ∀ a, (toFam.map f).1 a = some (e a) := by
  obtain ⟨h, hf⟩ := hf
  obtain ⟨B, lo, hi, hlt, hsep, hfit⟩ := g
  obtain ⟨B', lo', hi', hlt', hsep', hfit'⟩ := g'
  obtain rfl : B = B' := h
  obtain ⟨f, hfU⟩ := f
  obtain rfl : f = 𝟙 B := hf
  exact ⟨Equiv.refl _, fun a => congrFun ((DeltaN.cut n).map_id B.1) a⟩

/-- A locally constant factorization algebra on `r` copies of `ℝⁿ` sends the morphisms that enlarge
the boxes to equivalences. -/
theorem isInvertibleEdge_gridSheets (hH : IsFactorizationAlgebra C H)
    (hl : ∀ (W W' : Opens (Fin r × ULift.{u} (Fin n → ℝ))) (h : W ≤ W'),
      Nonempty (W ≃ₜ (Fin n → ℝ)) → Nonempty (W' ≃ₜ (Fin n → ℝ)) →
        IsInvertibleEdge (SSet.Edge.mk' (H.app _ (ComposableArrows.mk₁
          (OpenFam.single.map (homOfLE h))))))
    (φ : Under (FinPtd.of.{u} r)) {g g' : CubeFlagGrid.{u} n 0} (f : g ⟶ g') (hf : Enlarges f) :
    C.total.IsInvertibleEdge (H.app _ (ComposableArrows.mk₁
      ((gridSheets n r).map (X := (φ, g)) (Y := (φ, g')) (𝟙 φ, f)))) := by
  have hi := C.isSymmetricMonoidal.isCoCartesianFibration.1
  let u : Under.mk (𝟙 (FinPtd.of.{u} r)) ⟶ φ := Under.homMk φ.hom
  refine isInvertibleEdge_app_of_square (I := FinPtd.{u}) hi H
    (f := (gridSheets n r).map (X := (Under.mk (𝟙 _), g)) (Y := (Under.mk (𝟙 _), g')) (𝟙 _, f))
    (u := (gridSheets n r).map (X := (_, g)) (Y := (_, g)) (u, 𝟙 g))
    (v := (gridSheets n r).map (X := (_, g')) (Y := (_, g')) (u, 𝟙 g')) ?_ ?_
    (isCoCartesianEdge_gridSheets hH u g) (isCoCartesianEdge_gridSheets hH u g') ?_
  · rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  · obtain ⟨e, he⟩ := exists_equiv_of_enlarges hf
    refine (isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_app_of_members hH.1 _
      (finProdFinEquiv.symm.trans (((Equiv.refl _).prodCongr e).trans finProdFinEquiv))
      (fun a => (smash_map_eq_some_iff.{u} (𝟙 (FinPtd.of r)) (toFam.map f).1 a _).2 ?_)
      fun a => hl _ _ _
        ((nonempty_box_homeomorph _ _).map (sheetsOpenHomeomorph _ _).trans)
        ((nonempty_box_homeomorph _ _).map (sheetsOpenHomeomorph _ _).trans))
    have h := finProdFinEquiv.symm_apply_apply
      ((finProdFinEquiv.symm a).1, e (finProdFinEquiv.symm a).2)
    exact ⟨congrArg some (congrArg Prod.fst h).symm,
      (he _).trans (congrArg some (congrArg Prod.snd h).symm)⟩
  · have hb := ConcreteCategory.congr_hom (NatTrans.congr_app hH.1.1 (op ⦋1⦌)) (ComposableArrows.mk₁
      ((gridSheets n r).map (X := (φ, g)) (Y := (φ, g')) (𝟙 φ, f)))
    refine hb ▸ ?_
    obtain ⟨h, hf⟩ := hf
    have : IsIso f.1 := hf ▸ inferInstance
    have h₁ : IsIso ((DeltaN.cut n).map f.1.1) :=
      inferInstanceAs (IsIso ((CategoryOfElements.π _ ⋙ DeltaN.cut n).map f.1))
    have h₂ : IsIso (Prod.mkHom (𝟙 φ.right) ((DeltaN.cut n).map f.1.1)) :=
      (isIso_prod_iff _ _).2 ⟨inferInstance, h₁⟩
    exact (nerveMap_app_mk₁ (OpenFam.index (Fin r × ULift.{u} (Fin n → ℝ))) _).symm ▸
      isInvertibleEdge_nerve_mk₁
        (FinPtd.smash.map (Prod.mkHom (𝟙 φ.right) ((DeltaN.cut n).map f.1.1)))

end FactorizationHomology

namespace InfinityCat

variable {n r : ℕ} {V V' : SSet.{u}} {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}} {U : V' ⟶ V}

/-- **A locally constant factorization algebra on `r` copies of `ℝⁿ` is an `r`-tuple of algebras
with their tensor products.** -/
theorem IsPointedObjects.exists_family_of_sheets (h : IsPointedObjects q q' U)
    (hq : IsSymmetricMonoidal q) {H : nerve (OpenFam (Fin r × ULift.{u} (Fin n → ℝ))) ⟶ V}
    (hH : IsFactorizationAlgebra ⟨V, q, hq⟩ H)
    (hl : ∀ (W W' : Opens (Fin r × ULift.{u} (Fin n → ℝ))) (h : W ≤ W'),
      Nonempty (W ≃ₜ (Fin n → ℝ)) → Nonempty (W' ≃ₜ (Fin n → ℝ)) →
        IsInvertibleEdge (SSet.Edge.mk' (H.app _ (ComposableArrows.mk₁
          (OpenFam.single.map (homOfLE h)))))) :
    ∃ (T : gammaUnder.{u}.obj (op (r : SegalGamma)) ⊗ nerve (Globular.{u} (flagIndex n 0)) ⟶ V')
      (H' : nerve (OpenFam (Fin r × ULift.{u} (Fin n → ℝ))) ⟶ V'),
      IsOperadMap (OpenFam.proj _) q' H' ∧ H' ≫ U = H ∧
      T ≫ q' = _ ◁ nerveMap (CategoryOfElements.π (globularMaps.{u} _)) ≫ gammaBase.{u} n r ∧
      (∀ (x : (nerve (Globular.{u} (flagIndex n 0))) _⦋0⦌)
        (e : (gammaUnder.{u}.obj (op (r : SegalGamma))) _⦋1⦌),
        IsCoCartesianEdge q' (T.app _ (e, (nerve (Globular.{u} (flagIndex n 0))).σ 0 x))) ∧
      AreNaturallyEquivalentOver q' (_ ◁ nerveMap (FlagGrid.toBase : CubeFlagGrid.{u} n 0 ⥤ _) ≫ T)
        (nerveProd (Under (FinPtd.of.{u} r)) (CubeFlagGrid.{u} n 0) ≫
          nerveMap ((𝟭 _).prod FlagGrid.toFam ⋙ sheets _ r) ≫ H') := by
  obtain ⟨H', hH', e₁, hc⟩ := h.exists_isOperadMap_lift hq hH.1
  have : Quasicategory (gammaUnder.{u}.obj (op (r : SegalGamma))) :=
    inferInstanceAs (Quasicategory (nerve (Under (FinPtd.of.{u} r))))
  have hL := isLocalizationAt_whiskerLeft (B := gammaUnder.{u}.obj (op (r : SegalGamma)))
    (FlagGrid.isLocalizationAt_toBase (lt_flagUpper n 0)
      (fun _ _ _ h => sub_le_sub_right (Nat.cast_le.2 h) 1) (monotone_flagUpper n 0))
  have := quasicategory_tensorObj (gammaUnder.{u}.obj (op (r : SegalGamma)))
    (nerve (CubeFlagGrid.{u} n 0))
  have := quasicategory_tensorObj (gammaUnder.{u}.obj (op (r : SegalGamma)))
    (nerve (Globular.{u} (flagIndex n 0)))
  let L' := nerveProd (Under (FinPtd.of.{u} r)) (CubeFlagGrid.{u} n 0) ≫
    nerveMap (gridSheets n r) ≫ H'
  have hi (e) (he : whiskerEdges (gammaUnder.{u}.obj (op (r : SegalGamma)))
      (fun e => FlagGrid.Enlarges (ComposableArrows.hom e)) e) :
      V'.IsInvertibleEdge (L'.app _ e) := by
    obtain ⟨b, s, hs, rfl⟩ := he
    obtain ⟨g, g', f, rfl⟩ := ComposableArrows.mk₁_surjective s
    obtain ⟨φ, rfl⟩ := nerveEquiv.symm.surjective b
    refine h.isInvertibleEdge_of_app hq ?_
    have e := nerveMap_app_nerveProd (gridSheets n r) (𝟙 φ) f
    have e₂ := (ConcreteCategory.congr_hom (NatTrans.congr_app e₁ (op ⦋1⦌)) _).trans
      (congrArg (H.app _) e)
    refine (congrArg (fun d => V.IsInvertibleEdge (U.app _ (L'.app _ (d, ComposableArrows.mk₁ f))))
      (nerve.σ₀_mk₀_eq φ)).mpr ?_
    exact (congrArg V.IsInvertibleEdge e₂).mpr (isInvertibleEdge_gridSheets hH hl φ f hs)
  have hc' : (gammaUnder.{u}.obj (op (r : SegalGamma)) ◁ nerveMap (FlagGrid.toBase :
      CubeFlagGrid.{u} n 0 ⥤ _)) ≫ _ ◁ nerveMap (CategoryOfElements.π (globularMaps.{u} _)) ≫
        gammaBase.{u} n r = L' ≫ q' := by
    have e₂ : L' ≫ q' = nerveProd (Under (FinPtd.of.{u} r)) (CubeFlagGrid.{u} n 0) ≫
      nerveMap (gridSheets n r) ≫ OpenFam.proj _ := by
      rw [← hH'.1]
      simp only [L', Category.assoc]
    rw [e₂]
    rfl
  obtain ⟨T, hT, hE⟩ := exists_extension_over_of_isLocalizationAt (I := FinPtd.{u}) (q' := q')
    h.1.isCoCartesianFibration hL hi hc'
  refine ⟨T, H', hH', e₁, hT, fun x e => ?_, hE⟩
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨g, rfl⟩ := FlagGrid.exists_base_eq (lt_flagUpper n 0)
    (fun _ _ _ h => sub_le_sub_right (Nat.cast_le.2 h) 1) (monotone_flagUpper n 0) X
  obtain ⟨φ, φ', f, rfl⟩ := ComposableArrows.mk₁_surjective (C := Under (FinPtd.of.{u} r)) e
  refine (hE.isCoCartesianEdge_app_iff h.1.isCoCartesianFibration
    (ComposableArrows.mk₁ f, (nerve (CubeFlagGrid.{u} n 0)).σ 0 (nerveEquiv.symm g))).2 ?_
  have e := nerveMap_app_nerveProd (gridSheets n r) f (𝟙 g)
  refine (congrArg (fun d => IsCoCartesianEdge q' (L'.app _ (ComposableArrows.mk₁ f, d)))
    (nerve.σ₀_mk₀_eq g)).mpr ?_
  exact (congrArg (fun d => IsCoCartesianEdge q' (H'.app _ d)) e).mpr
    (hc _ (isCoCartesianEdge_gridSheets hH f g))

end InfinityCat

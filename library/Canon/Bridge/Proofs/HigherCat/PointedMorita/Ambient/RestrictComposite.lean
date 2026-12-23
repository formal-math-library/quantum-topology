import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.BarPreservation
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.TrailingComposite
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.ParameterSegal

/-!
# Composite algebras of a shape and restriction

With good relative tensor products the bar diagrams of algebras of algebras of a shape have
colimits at every vertex of the shape, kept by the arrows out of it.  So such an algebra is
composite exactly when all its values at vertices are, and restriction along a map of shapes keeps
composite algebras.

## Main results

* `Canon.SymmetricMonoidalQuasicategory.isCompositeAlgebra_iff_evalTransform`
* `Canon.SymmetricMonoidalQuasicategory.isCompositeAlgebra_push_shapeRestrict`
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

open MultiSimplex

namespace NerveSection

variable {I : Type} [SmallCategory I] {F : I ⥤ SSet.{u}} {X X' : SSet.{0}} {p : X ⟶ nerve I}

/-- Evaluation after restriction is evaluation at the image. -/
theorem restrictSpace_evalSpace (φ : X' ⟶ X) (v : X' _⦋0⦌) :
    restrictSpace φ ≫ evalSpace (p := φ ≫ p) (F := F) v =
      evalSpace (p := p) (φ.app _ v) := by
  refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun (s : NerveSection _ F) ↦ ?_
  have e := NatTrans.naturality_apply φ (SimplexCategory.const k.unop ⦋0⦌ 0).op v
  let top := SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)
  refine map_app_congr
    (x := ((φ.app k (X'.map (SimplexCategory.const k.unop ⦋0⦌ 0).op v), top) :
      (X ⊗ SSet.stdSimplex.obj k.unop).obj k))
    (y := ((X.map (SimplexCategory.const k.unop ⦋0⦌ 0).op (φ.app _ v), top) :
      (X ⊗ SSet.stdSimplex.obj k.unop).obj k)) s (Prod.ext e rfl) _ _ ?_
  refine Eq.symm ?_
  exact eqToHom_trans_assoc _ _ _

end NerveSection

/-- An arrow followed by its retraction drops out of a composite. -/
theorem comp_comp_retraction {C : Type*} [Category C] {A B D E F : C} {a : A ⟶ B} {b : B ⟶ D}
    {c : D ⟶ E} {d : E ⟶ F} {i : F ⟶ E} {P : C} {f : P ⟶ A} (h : d ≫ i = 𝟙 E) :
    (f ≫ a ≫ b ≫ c ≫ d) ≫ i = ((f ≫ a) ≫ b) ≫ c := by
  simp only [Category.assoc, h, Category.comp_id]

/-- A natural square of arrows with inverses gives one of the inverses. -/
theorem comp_eq_of_inverses {C : Type*} [Category C] {A A' B B' : C} {g : A ⟶ A'} {f : B ⟶ B'}
    {i : A ⟶ B} {i' : A' ⟶ B'} {j : B ⟶ A} {j' : B' ⟶ A'} (w : g ≫ i' = i ≫ f) (h : j ≫ i = 𝟙 B)
    (h' : i' ≫ j' = 𝟙 A') : j ≫ g = f ≫ j' := by
  rw [← Category.comp_id g, ← h', reassoc_of% w, reassoc_of% h]

/-- An identity drops out of a composite. -/
theorem comp_comp_of_eq_id {C : Type*} [Category C] {P A B E F : C} {f : P ⟶ A} {a : A ⟶ B}
    {b : B ⟶ E} {c : E ⟶ E} {d : E ⟶ F} (h : c = 𝟙 E) :
    f ≫ a ≫ b ≫ d = (f ≫ a ≫ b ≫ c) ≫ d := by
  subst h
  simp only [Category.comp_id, Category.assoc]

namespace SymmetricMonoidalQuasicategory

open NerveSection
open SegalGamma (gridsAt)

variable (S : SymmetricMonoidalQuasicategory.{u}) {k r : ℕ}

/-- Every power of the grids is an `E_k`-monoidal quasicategory with bar colimits along lines,
if the relative tensor products are good. -/
theorem exists_enMonoidal_gridDiagram (hk : 1 ≤ k)
    (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn k)) (m : SegalGamma) :
    ∃ C : EnMonoidalQuasicategory.{u} k,
      C.diagram = (S.gridDiagram k).obj m ∧ C.HasLineBarColimits := by
  obtain ⟨C, hC⟩ := exists_enMonoidal_of_segal (F := S.gridDiagram k) (a := m)
    (fun β : Fin m.card ↦ SegalGamma.proj m.card β) (fun _ _ ↦ S.isQuasicategory _)
    (fun x ↦ S.segal_gridDiagram m.card x) (S.underlyingEn k) rfl
  refine ⟨C, hC, EnMonoidalQuasicategory.hasLineBarColimits_of_hasBarColimits hk C fun i ↦ ?_⟩
  rw [hC]
  exact hasBarColimits_of_isCategoricalEquivalence_pi (ι := Fin m.card)
    (G := fun _ ↦ (lineThrough i).op ⋙ (S.gridDiagram k).obj (SegalGamma.mk 1))
    (fun _ _ ↦ S.isQuasicategory _)
    (fun β ↦ Functor.whiskerLeft _ ((S.gridDiagram k).map (SegalGamma.proj m.card β)))
    (fun _ ↦ S.isQuasicategory _) (fun _ ↦ S.segal_gridDiagram m.card _) fun _ ↦ hgood i

variable {j : SegalGamma} {X X' : SSet.{0}} {p : X ⟶ nerve (MultiSimplex r)ᵒᵖ}
  {a : MultiSimplex k}
  {s : NerveSection (nerveMap (Over.forget a).op) (((S.shapeAlgebras p).gridDiagram k).obj j)}
  (hk : 1 ≤ k) (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn k))
  (halg : s.PreservesCocartesian (inert k))

include hk hgood halg

/-- The bar diagrams of an algebra of algebras of a shape have pointwise colimits. -/
theorem hasPointwiseColimits_ι₀_barMap (φ : one k ⟶ a) :
    HasPointwiseColimits ((SSet.ι₀ ≫ barMap s φ) ≫
      (invertingPart p ((gridsAt k j ⋙ S.gridDiagram r).obj (op (one k)))
        (inertEdges p)).ι) := fun v ↦ by
  let y := (chain p v).right
  let m := SegalGamma.smash.obj (j, (SegalGamma.ofSimplices r).obj y)
  let t : NerveSection (nerveMap (Over.forget a).op) ((S.gridDiagram k).obj m) :=
    s.push (S.evalTransform j p v)
  have halgt : t.PreservesCocartesian (inert k) := fun e h he ↦
    SSet.isEquivalenceEdge_mk'_app (halg e h he) _
  obtain ⟨C, hC, hline⟩ := S.exists_enMonoidal_gridDiagram hk hgood m
  obtain ⟨t', halg', ht', hagree⟩ : ∃ t' : NerveSection (nerveMap (Over.forget a).op)
      ((S.gridDiagram k).obj m), t'.PreservesCocartesian (inert k) ∧ IsCompositeAlgebra t' ∧
        t'.pullback (nerveMap (cellularOver a).ι.op) =
          t.pullback (nerveMap (cellularOver a).ι.op) := by
    revert halgt
    generalize t = t
    revert t
    rw [← hC]
    intro t halgt
    have ht₀ : NerveSection.IsCellularAlgebra (k := a)
        (t.pullback (nerveMap (cellularOver a).ι.op)) :=
      fun e _ he ↦ halgt (e ⋙ (cellularOver a).ι.op) (isStronglyCocartesian_forget_op _ _) he
    obtain ⟨t', hext, hagree⟩ := NerveSection.exists_leftExtension_cellular hline ht₀
    have hcell : t'.pullback (nerveMap (cellularOver a).ι.op) =
        t.pullback (nerveMap (cellularOver a).ι.op) :=
      NerveSection.ext (funext fun _ ↦ funext fun x ↦ eq_of_heq (hagree x))
    have hst := hext.isStablyComposite hline (hcell.symm ▸ ht₀)
    exact ⟨t', hst.1, hst.isCompositeAlgebra, hcell⟩
  let G := (gridsAt k j ⋙ S.gridDiagram r).obj (op (one k))
  let iso := fun c ↦ S.diagram.map ((gridSwapIso k r).hom.app (j, (op (one k), c)))
  let inv := fun c ↦ S.diagram.map ((gridSwapIso k r).inv.app (j, (op (one k), c)))
  have hinv : ∀ c, iso c ≫ inv c = 𝟙 _ := fun c ↦ by
    rw [← S.diagram.map_comp, Iso.hom_inv_id_app, S.diagram.map_id]
  obtain ⟨z, hz⟩ := exists_ι₁_barMap t' φ
  refine ⟨barMap t' φ ≫ inv y, (inv y).app _ z, ?_, ?_, fun c h ↦ ?_⟩
  · have e := ι₀_barMap_congr hagree φ
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ inv y)
      (e.trans (congrArg (SSet.ι₀ ≫ ·) (barMap_push s _ φ))))).trans ?_
    exact comp_comp_retraction (hinv y)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz).trans (SSet.const_comp _ _))
  · let f := SegalGamma.smash.map (CategoryTheory.Prod.mkHom (𝟙 j)
      ((SegalGamma.ofSimplices r).map h) :
        (j, (SegalGamma.ofSimplices r).obj y) ⟶ (j, (SegalGamma.ofSimplices r).obj c))
    let F := ((S.gridDiagram k).map f).app (op (one k))
    have hinv' : ∀ c, inv c ≫ iso c = 𝟙 _ := fun c ↦ by
      rw [← S.diagram.map_comp, Iso.inv_hom_id_app, S.diagram.map_id]
    have hnat : G.map h ≫ iso c = iso y ≫ F := by
      have hn := congrArg S.diagram.map ((gridSwapIso k r).hom.naturality
        (CategoryTheory.Prod.mkHom (𝟙 j) (CategoryTheory.Prod.mkHom (𝟙 (op (one k))) h) :
          (j, (op (one k), y)) ⟶ (j, (op (one k), c))))
      rw [S.diagram.map_comp, S.diagram.map_comp] at hn
      refine Eq.trans ?_ (hn.trans (congrArg (iso y ≫ ·) ?_))
      · refine congrArg (fun a ↦ S.diagram.map (SegalGamma.smash.map a) ≫ iso c) (Prod.ext ?_ rfl)
        refine Eq.symm (Eq.trans (congrArg SegalGamma.smash.map ?_)
          (SegalGamma.smash.map_id (j, (SegalGamma.ofSimplices k).obj (op (one k)))))
        exact Prod.ext rfl ((SegalGamma.ofSimplices k).map_id (op (one k)))
      · rfl
    have hc := S.isCompositeAlgebra_gridDiagram_map hk hgood halg' ht' f
    have hz' : SSet.ι₁ ≫ barMap t' φ ≫ F = SSet.const (F.app _ z) := by
      rw [← Category.assoc, hz, SSet.const_comp]
    have e := barMap_push t' ((S.gridDiagram k).map f) φ
    have hcol := (isCompositeAlgebra_iff_cylinder _).1 hc φ _
      ((congrArg (SSet.ι₁ ≫ ·) e).trans hz')
    rw [e] at hcol
    have : SSet.Quasicategory (G.obj c) := S.isQuasicategory _
    have hi : IsIso (inv c) := S.diagram.map_isIso _
    have hnat' : inv y ≫ G.map h = F ≫ inv c := comp_eq_of_inverses hnat (hinv' y) (hinv c)
    refine Eq.mpr (congrArg₂ SSet.IsColimitCylinder
      ((Category.assoc _ _ _).trans ((congrArg (barMap t' φ ≫ ·) hnat').trans
        (Category.assoc _ _ _).symm)) ?_)
      ((@SSet.isColimitCylinder_comp_isIso_iff _ _ _ _ _ hz' (inv c) hi).2 hcol)
    exact congrArg (fun g : ((S.gridDiagram k).obj m).obj (op (one k)) ⟶ G.obj c ↦
      g.app (op ⦋0⦌) z) hnat'

/-- A composite algebra of algebras of a shape is composite at every vertex. -/
theorem isCompositeAlgebra_push_evalTransform (hs : IsCompositeAlgebra s) (v : X _⦋0⦌) :
    IsCompositeAlgebra (s.push (S.evalTransform j p v)) := by
  refine (isCompositeAlgebra_iff_cylinder _).2 fun φ z hz ↦ ?_
  let y := (chain p v).right
  let G := (gridsAt k j ⋙ S.gridDiagram r).obj (op (one k))
  let sw := S.diagram.map ((gridSwapIso k r).hom.app (j, (op (one k), y)))
  have hsw : IsIso sw := S.diagram.map_isIso _
  let R := (invertingPart p G (inertEdges p)).ι ≫ evalSpace v ≫ G.map (𝟙 y)
  obtain ⟨x, hx⟩ := exists_ι₁_barMap s φ
  have hpt := IsPointwiseColimit.of_isColimitCylinder (F := G) (fun _ ↦ S.isQuasicategory _)
    (S.hasPointwiseColimits_ι₀_barMap hk hgood halg φ)
    ((isCompositeAlgebra_iff_cylinder s).1 hs φ x hx) v y (𝟙 y)
  have hpt' : SSet.IsColimitCylinder (barMap s φ ≫ R) (R.app _ x) :=
    (congrArg (fun q ↦ SSet.IsColimitCylinder q _) (Category.assoc _ _ _)).mp hpt
  have e : barMap (s.push (S.evalTransform j p v)) φ = (barMap s φ ≫ R) ≫ sw := by
    exact (barMap_push _ _ φ).trans (comp_comp_of_eq_id (G.map_id y))
  have hR : SSet.ι₁ ≫ barMap s φ ≫ R = SSet.const (R.app _ x) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R) hx).trans (SSet.const_comp _ _))
  obtain rfl : z = sw.app _ (R.app _ x) := const_barIndex_injective (hz.symm.trans
    ((congrArg (SSet.ι₁ ≫ ·) e).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ sw) hR).trans (SSet.const_comp _ _)))))
  rw [e]
  exact (@SSet.isColimitCylinder_comp_isIso_iff _ _ _ _ _ hR sw hsw).2 hpt'

/-- An algebra of algebras of a shape is composite exactly when it is at every vertex. -/
theorem isCompositeAlgebra_iff_evalTransform :
    IsCompositeAlgebra s ↔ ∀ v, IsCompositeAlgebra (s.push (S.evalTransform j p v)) :=
  ⟨fun hs v ↦ S.isCompositeAlgebra_push_evalTransform hk hgood halg hs v,
    S.isCompositeAlgebra_of_evalTransform hk hgood halg⟩

omit hk hgood halg in
/-- The values at a vertex after restriction are those at its image. -/
theorem push_shapeRestrict_evalTransform (φ : X' ⟶ X) (v : X' _⦋0⦌) :
    (s.push (Functor.whiskerLeft (gridsAt k j) (S.shapeRestrict p φ))).push
        (S.evalTransform j (φ ≫ p) v) =
      s.push (S.evalTransform j p (φ.app _ v)) := by
  refine NerveSection.ext (funext fun m ↦ funext fun x ↦ ?_)
  exact congrArg _ (ConcreteCategory.congr_hom
    (NatTrans.congr_app (restrictSpace_evalSpace φ v) m) _)

/-- Restriction along a map of shapes keeps composite algebras. -/
theorem isCompositeAlgebra_push_shapeRestrict (φ : X' ⟶ X) (hs : IsCompositeAlgebra s) :
    IsCompositeAlgebra (s.push (Functor.whiskerLeft (gridsAt k j) (S.shapeRestrict p φ))) := by
  have halg' : (s.push (Functor.whiskerLeft (gridsAt k j)
      (S.shapeRestrict p φ))).PreservesCocartesian (inert k) :=
    fun e h he ↦ SSet.isEquivalenceEdge_mk'_app (halg e h he) _
  refine (S.isCompositeAlgebra_iff_evalTransform hk hgood halg').2 fun v ↦ ?_
  exact (congrArg IsCompositeAlgebra (S.push_shapeRestrict_evalTransform φ v)).mpr
    (S.isCompositeAlgebra_push_evalTransform hk hgood halg hs _)

end SymmetricMonoidalQuasicategory

end Canon

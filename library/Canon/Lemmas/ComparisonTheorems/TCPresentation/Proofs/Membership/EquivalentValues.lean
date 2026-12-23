/-
Algebras with equivalent values are equivalent.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Complete
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.ValueSquares
import Canon.Lemmas.InfinityCat.CatTransfer.EdgeEnds
import Canon.Lemmas.InfinityCat.Monadicity.MonadOfAdjunction
import Canon.Lemmas.Links3.Proofs.InfinityCat.Quasicategory

/-!
# Algebras in the powers with equivalent values

Evaluation at the identity of `⟨k⟩` sends a map over `N((Δⁿ)ᵒᵖ)` into the `k`-th power of a
symmetric monoidal infinity-category to a map over `N(Fin_*)`.  Two maps over the base are
equivalent as soon as their values are, by a homotopy over `N(Fin_*)` whose components are
equivalences.  In a `Γ`-object of composite algebras in rows the spaces with no maps between
algebras are the cores of the infinity-categories of algebras.

## Main results

* `ComparisonTheorems.TCPresentation.exists_equivalenceEdge_of_powerValue`
* `ComparisonTheorems.TCPresentation.exists_iso_core_rowAlg`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat HigherCat HigherCat.Bridge

namespace ComparisonTheorems.TCPresentation

section Fibre

variable {V S O : SSet.{u}} [Quasicategory S] {q : V ⟶ S} [InnerFibration q] {b : O ⟶ S}

/-- A homotopy over the base all of whose components are equivalences is an equivalence of the
infinity-category of maps over the base. -/
theorem exists_equivalenceEdge_of_homotopy {h : O ⊗ Δ[1] ⟶ V} (hb : h ≫ q = fst _ _ ≫ b)
    (he : ∀ x : O _⦋0⦌, IsEquivalenceEdge_o
      (Edge.mk' (h.app _ (O.σ 0 x, stdSimplex.objEquiv.symm (𝟙 _)))))
    {x y : (fibre ((ihom O).map q) (homVertexEquiv O S b) : SSet.{u}) _⦋0⦌}
    (hx : x.1 = homVertexEquiv O V (ι₀ ≫ h)) (hy : y.1 = homVertexEquiv O V (ι₁ ≫ h)) :
    ∃ e : Edge x y, IsEquivalenceEdge_o e := by
  have := quasicategory_of_innerFibration q
  let F := fibre ((ihom O).map q) (homVertexEquiv O S b)
  have hF : Quasicategory (F : SSet.{u}) := quasicategory_fibre _ _
  let G := MonoidalClosed.curry h
  have hG : G ≫ (ihom O).map q = SSet.const (homVertexEquiv O S b) := by
    refine (MonoidalClosed.curry_natural_right h q).symm.trans ?_
    rw [hb, Monadicity.curry_fst_eq_const]
  let L : (Δ[1] : SSet.{u}) ⟶ (F : SSet.{u}) := Subcomplex.lift G (range_le_fibre _ _ _ hG)
  obtain ⟨h₀, h₁⟩ := CatTransfer.homVertexEquiv_symm_ends (Edge.mk' (yonedaEquiv G))
  have hu : MonoidalClosed.uncurry (yonedaEquiv.symm (Edge.mk' (yonedaEquiv G)).edge) = h := by
    rw [Edge.mk'_edge, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  rw [hu] at h₀ h₁
  let e : Edge x y := Edge.mk (yonedaEquiv L)
    (Subtype.ext (((Equiv.eq_symm_apply _).1 h₀).symm.trans hx.symm))
    (Subtype.ext (((Equiv.eq_symm_apply _).1 h₁).symm.trans hy.symm))
  refine ⟨e, isEquivalenceEdge_of_edge_eq (e := Edge.mk' (yonedaEquiv L)) rfl ?_⟩
  refine isEquivalenceEdge_of_fibre (F := (ihom O).map q) hasEquivalenceHornLifts
    (fibre_ι_comp _ _) (fun u hu => ⟨Subcomplex.lift u (range_le_fibre _ _ _ hu),
      Subcomplex.lift_ι _ _⟩) _ ?_
  refine (isEquivalenceEdge_iff_evalVertex _).2 fun k => ?_
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (he k)
  exact (congrArg (fun g => h.app (op ⦋1⦌) (O.map (Quiver.Hom.op g) k,
    stdSimplex.objEquiv.symm (𝟙 _))) (Subsingleton.elim _ _)).trans
      (evalVertex_yonedaEquiv_curry h k).symm

variable {D : SSet.{u}} {E : ((ihom O).obj D).Subcomplex} {ψ : D ⟶ V}
  {e : (E : SSet.{u}) ⟶ (fibre ((ihom O).map q) (homVertexEquiv O S b) : SSet.{u})}
  (hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp e)
  (heι : e ≫ Subcomplex.ι _ = E.ι ≫ (ihom O).map ψ)

include heι in
omit [Quasicategory S] [InnerFibration q] in
/-- The image of a point under composition with a map. -/
theorem app_val_eq_homVertexEquiv (x : (E : SSet.{u}) _⦋0⦌) :
    (e.app _ x).1 = homVertexEquiv O V ((homVertexEquiv O D).symm x.1 ≫ ψ) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app heι _) x).trans ?_
  refine ((Equiv.symm_apply_eq _).1 ?_)
  exact homVertexEquiv_symm_ihom_map _ _

include heι in
omit [Quasicategory S] [InnerFibration q] in
/-- The image of a point lies over the base. -/
theorem comp_eq_of_val_eq (x : (E : SSet.{u}) _⦋0⦌) :
    ((homVertexEquiv O D).symm x.1 ≫ ψ) ≫ q = b := by
  refine (homVertexEquiv O S).injective (Eq.trans ?_
    ((vertex_mem_fibre_iff _ _ _).1 (e.app _ x).2))
  rw [app_val_eq_homVertexEquiv heι]
  refine ((Equiv.symm_apply_eq _).1 ?_).symm
  rw [homVertexEquiv_symm_ihom_map, Equiv.symm_apply_apply]

include hrlp heι

/-- Points with equivalent images under a trivial fibration onto the maps over the base are
equivalent. -/
theorem exists_equivalenceEdge_of_rlp {h : O ⊗ Δ[1] ⟶ V} (hb : h ≫ q = fst _ _ ≫ b)
    (he : ∀ x : O _⦋0⦌, IsEquivalenceEdge_o
      (Edge.mk' (h.app _ (O.σ 0 x, stdSimplex.objEquiv.symm (𝟙 _)))))
    {x y : (E : SSet.{u}) _⦋0⦌} (hx : ι₀ ≫ h = (homVertexEquiv O D).symm x.1 ≫ ψ)
    (hy : ι₁ ≫ h = (homVertexEquiv O D).symm y.1 ≫ ψ) :
    ∃ g : Edge x y, IsEquivalenceEdge_o g := by
  obtain ⟨f, hf⟩ := exists_equivalenceEdge_of_homotopy hb he (x := e.app _ x) (y := e.app _ y)
    ((app_val_eq_homVertexEquiv heι x).trans (congrArg _ hx.symm))
    ((app_val_eq_homVertexEquiv heι y).trans (congrArg _ hy.symm))
  obtain ⟨g, hg⟩ := exists_edge_of_rlp hrlp f
  exact ⟨g, isEquivalenceEdge_of_rlp hrlp (isEquivalenceEdge_of_edge_eq hg.symm hf)⟩

omit [Quasicategory S] [InnerFibration q] in
/-- Every map over the base is an image under a trivial fibration onto these maps. -/
theorem exists_vertex_of_rlp {a : O ⟶ V} (ha : a ≫ q = b) :
    ∃ x : (E : SSet.{u}) _⦋0⦌, (homVertexEquiv O D).symm x.1 ≫ ψ = a := by
  have ha' : ((ihom O).map q).app _ (homVertexEquiv O V a) = homVertexEquiv O S b := by
    refine ((Equiv.symm_apply_eq _).1 ?_)
    rw [homVertexEquiv_symm_ihom_map, Equiv.symm_apply_apply, ha]
  obtain ⟨x, hx⟩ := exists_app_eq_of_rlp hrlp
    ⟨homVertexEquiv O V a, (vertex_mem_fibre_iff _ _ _).2 ha'⟩
  exact ⟨x, (homVertexEquiv O V).injective
    ((app_val_eq_homVertexEquiv heι x).symm.trans (congrArg Subtype.val hx))⟩

end Fibre

section Power

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {n : ℕ} {k : SegalGamma} {I : Fin n → SimplexCategory}

/-- The value at the identity of `⟨k⟩` of a map into the `k`-th power of an infinity-category. -/
noncomputable def powerValue {O : SSet.{u}}
    (z : ((ihom O).obj (deltaPower q n k : SSet.{u})) _⦋0⦌) : O ⟶ V :=
  (homVertexEquiv O _).symm z ≫ (deltaPower q n k).ι ≫ fst _ _ ≫ evalAt (gammaIdentity k) V

/-- Every map with the right composite to the base is a value of a map over the base. -/
theorem exists_powerValue_eq (hq : IsCoCartesianFibration q) {a : NDelta.over.{u} I ⟶ V}
    (ha : a ≫ q = valueBase k I) :
    ∃ x : (overHom (NDelta.overProj.{u} I) (deltaPower.proj q n k) : SSet.{u}) _⦋0⦌,
      powerValue x.1 = a := by
  obtain ⟨e, he, heι⟩ := exists_rlp_overHom_value hq k I
  exact exists_vertex_of_rlp he heι ha

/-- The values of the maps over the base. -/
theorem powerValue_comp (hq : IsCoCartesianFibration q)
    (x : (overHom (NDelta.overProj.{u} I) (deltaPower.proj q n k) : SSet.{u}) _⦋0⦌) :
    powerValue x.1 ≫ q = valueBase k I := by
  obtain ⟨e, -, heι⟩ := exists_rlp_overHom_value hq k I
  exact comp_eq_of_val_eq heι x

/-- Maps into a power with equivalent values are equivalent. -/
theorem exists_equivalenceEdge_of_powerValue (hq : IsCoCartesianFibration q)
    {x x' : (overHom (NDelta.overProj.{u} I) (deltaPower.proj q n k) : SSet.{u}) _⦋0⦌}
    {h : NDelta.over.{u} I ⊗ Δ[1] ⟶ V} (hb : h ≫ q = fst _ _ ≫ valueBase k I)
    (he : ∀ x : (NDelta.over.{u} I) _⦋0⦌, IsEquivalenceEdge_o
      (Edge.mk' (h.app _ ((NDelta.over.{u} I).σ 0 x, stdSimplex.objEquiv.symm (𝟙 _)))))
    (h₀ : ι₀ ≫ h = powerValue x.1) (h₁ : ι₁ ≫ h = powerValue x'.1) :
    ∃ e : Edge x x', IsEquivalenceEdge_o e := by
  obtain ⟨e, hrlp, heι⟩ := exists_rlp_overHom_value hq k I
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  exact exists_equivalenceEdge_of_rlp hrlp heι hb he h₀ h₁

end Power

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}

/-- Maps out of a point are their values. -/
theorem isIso_constMaps {j : SimplexCategory} (hj : j = ⦋0⦌) (C : SSet.{u}) :
    IsIso (constMaps (SSet.stdSimplex.{u}.obj j) C) := by
  subst hj
  exact isIso_curry_snd_point C

/-- At a multi-index with no maps between algebras the space of a `Γ`-object of composite algebras
in rows is the core of the algebras of a row. -/
theorem exists_iso_core_rowAlg {ι : Y ⟶ rowsAmbient 𝒱 n} {k : SegalGamma}
    {K : Fin (n + 1 + m) → SimplexCategory} (hm : Mono ((ι.app k).app (op K)))
    (hr : Subcomplex.range ((ι.app k).app (op K)) =
      rowLevel π n k ((takeFunctor (n + 1) m).obj K) ((dropFunctor (n + 1) m).obj K))
    (hj : (takeFunctor (n + 1) m).obj K (Fin.last n) = ⦋0⦌) :
    ∃ θ : (Y.obj k).obj (op K) ≅
        (core (rowAlg π n k ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
          ((dropFunctor (n + 1) m).obj K) : SSet.{u}) : SSet.{u}),
      θ.hom ≫ (core _).ι ≫ rowAlgIncl π k _ _ ≫ constMaps _ _ = (ι.app k).app (op K) := by
  let u := (takeFunctor (n + 1) m).obj K
  let l := (dropFunctor (n + 1) m).obj K
  have := isIso_constMaps hj (rowAlg π n k ((initFunctor n).obj u) l : SSet.{u})
  have hc : IsIso (coreMap (constMaps (SSet.stdSimplex.{u}.obj (u (Fin.last n)))
      (rowAlg π n k ((initFunctor n).obj u) l : SSet.{u}))) :=
    ⟨coreMap (inv (constMaps _ _)), by rw [← coreMap_comp, IsIso.hom_inv_id, coreMap_id],
      by rw [← coreMap_comp, IsIso.inv_hom_id, coreMap_id]⟩
  obtain ⟨θ, hθ⟩ := @exists_iso_comp_eq_of_range_eq _ _ _
    ((ι.app k).app (op K)) (levelIncl π n k u l) hm (mono_levelIncl π k u l)
    (hr.trans (Subcomplex.range_comp _ _).symm)
  refine ⟨θ ≪≫ (asIso (coreMap (constMaps _ _))).symm, ?_⟩
  rw [Iso.trans_hom, Category.assoc, ← hθ]
  refine congrArg (θ.hom ≫ ·) ((Iso.inv_comp_eq _).2 ?_)
  have hn := curry_snd_comp_map (SSet.stdSimplex.{u}.obj (u (Fin.last n)))
    (rowAlgIncl π k ((initFunctor n).obj u) l)
  rw [CategoryTheory.Functor.map_comp] at hn
  refine (congrArg ((core _).ι ≫ ·) hn.symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (coreMap_ι _).symm).trans
    ((Category.assoc _ _ _).trans (congrArg (coreMap _ ≫ ·) (Category.assoc _ _ _).symm)))

/-- Equivalent maps are naturally equivalent. -/
theorem areNaturallyEquivalent_of_edge {O D : SSet.{u}} [Quasicategory D]
    {x y : ((ihom O).obj D) _⦋0⦌} {g : Edge x y} (hg : IsEquivalenceEdge_o g) :
    AreNaturallyEquivalent ((homVertexEquiv O D).symm x) ((homVertexEquiv O D).symm y) := by
  obtain ⟨h₀, h₁⟩ := CatTransfer.homVertexEquiv_symm_ends g
  refine ⟨_, h₀, h₁, fun k => ?_⟩
  rw [isInvertibleEdge_iff_isEquivalenceEdge, ← Canon.comp_evalVertex, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply]
  exact isEquivalenceEdge_mk'_app (isEquivalenceEdge_of_edge_eq (e := g) rfl hg) _

variable {k : SegalGamma} {I : Fin n → SimplexCategory} {l : Fin m → SimplexCategory}

/-- A map equivalent to an algebra of the row at `(0, …, 0)` is one. -/
theorem mem_rowAlg_of_edge (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    (hl : l = zeroIndex m) {x y : (rowHom π n k I l : SSet.{u}) _⦋0⦌} {g : Edge x y}
    (hg : IsEquivalenceEdge_o g) (hx : x.1 ∈ (rowAlg π n k I l).obj (op ⦋0⦌)) :
    y.1 ∈ (rowAlg π n k I l).obj (op ⦋0⦌) := by
  subst hl
  have := innerFibration_deltaPower_proj (hπ (op (zeroIndex m))) (n := n) k
  have := quasicategory_of_innerFibration_nDelta
    (deltaPower.proj (π.app (op (zeroIndex m))) n k)
  rw [rowAlg_zeroIndex] at hx ⊢
  rw [← (homVertexEquiv _ _).apply_symm_apply x.1, homVertexEquiv_mem_compositeAlg_iff] at hx
  rw [← (homVertexEquiv _ _).apply_symm_apply y.1, homVertexEquiv_mem_compositeAlg_iff]
  refine (DeltaAlg.isComposite_iff_of_areNaturallyEquivalent _ _
    (areNaturallyEquivalent_of_edge (g := g.map (rowHom π n k I (zeroIndex m)).ι) ?_)).1 hx
  exact hg.map fun J => J.map _

/-- Equivalent maps over the base which are algebras of a row are equivalent algebras. -/
theorem exists_equivalenceEdge_rowAlg {x y : (rowAlg π n k I l : SSet.{u}) _⦋0⦌}
    {g : Edge ((Subcomplex.homOfLE (rowAlg_le_rowHom π k I l)).app _ x)
      ((Subcomplex.homOfLE (rowAlg_le_rowHom π k I l)).app _ y)} (hg : IsEquivalenceEdge_o g) :
    ∃ f : Edge x y, IsEquivalenceEdge_o f := by
  have hmem : g.edge ∈ ((rowHom π n k I l : SSet.{u}).fullSubcomplex_o
      (IsRowAlg π n k I l)).obj (op ⦋1⦌) := fun i => by
    rw [g.map_const]
    fin_cases i
    · exact x.2
    · exact y.2
  let e : Edge ((rowAlgIso π n k I l).hom.app _ x) ((rowAlgIso π n k I l).hom.app _ y) :=
    Edge.mk ⟨g.edge, hmem⟩ (Subtype.ext g.src_eq) (Subtype.ext g.tgt_eq)
  have he : IsEquivalenceEdge_o e :=
    isEquivalenceEdge_fullSubcomplex e (isEquivalenceEdge_of_edge_eq (e := g) rfl hg)
  exact ⟨e.map (rowAlgIso π n k I l).inv, he.map fun J => J.map _⟩

end ComparisonTheorems.TCPresentation

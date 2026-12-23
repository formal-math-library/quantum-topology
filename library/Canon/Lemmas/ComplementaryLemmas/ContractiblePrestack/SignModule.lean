import Canon.Lemmas.ComplementaryLemmas.ContractiblePrestack.Circle
import Canon.Lemmas.InfinityCat.LeftAdjointImageTransfer

/-!
# A D-module on a classifying prestack that does not come from the point

Let a group `G` have a nontrivial character with values `1` and `-1`.  The unit with the action by
this character is a D-module on the classifying prestack of `G`.  It is not the pullback of a
D-module on the point, not even up to equivalence, because a loop acts on it by `-1`.

## Main results

* `ComplementaryLemmas.ContractiblePrestack.exists_notMem_essentialImage`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open DerivedGeometry DerivedGeometry.SemifreeModule DerivedGeometry.Prestack
open FurtherNotions.PerfectModules FurtherTheory.IntegralKernel
open CoherentNerve (nerveEdge ofNerve)

noncomputable section

namespace ComplementaryLemmas.ContractiblePrestack

/-- A diagram that is equivalent to a constant one sends the loops of the shape to identities. -/
theorem homMk_map_eq_id_of_iso_const {K D : SSet.{u}} [Quasicategory D] {p : K ⟶ D} {m : D _⦋0⦌}
    (i : hoObj ((constFunctor K D).app _ m) ≅ hoObj (diagramVertex p)) {a : K _⦋0⦌}
    (g : Edge a a) {b : D _⦋0⦌} (f : Edge b b) (hf : p.app _ g.edge = f.edge) :
    Truncated.HomotopyCategory.homMk f.toTruncated = 𝟙 _ := by
  refine homMk_eq_id_of_iso_const i g f ?_
  let σ : (Δ[1] : SSet.{u}) ⟶ K := SSet.yonedaEquiv.symm g.edge
  have hv : (SSet.const (diagramVertex p) : Δ[1] ⟶ _) =
      stdSimplex.isTerminalObj₀.from _ ≫ MonoidalClosed.curry (fst K Δ[0] ≫ p) := by
    rw [← comp_const (stdSimplex.isTerminalObj₀.from _), ← SSet.yonedaEquiv_symm_zero,
      diagramVertex, Equiv.symm_apply_apply]
  have e : lift (SSet.const (diagramVertex p)) (𝟙 _) ≫ evalHomotopy D σ = σ ≫ p := by
    rw [evalHomotopy, comp_lift_assoc, lift_snd_assoc, lift_fst, Category.id_comp, hv,
      ← lift_whiskerLeft_assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
      lift_fst_assoc]
  rw [e, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hf]

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {G : Type (u + 1)} [Group G]

/-- The action of a group on a module by a character with values `1` and `-1`. -/
def signFunctor (L : (semifreeModules R).Obj) (χ : G →* ℤˣ) :
    SingleObj G ⥤ (semifreeModules R).Obj where
  obj _ := L
  map g := moduleHom ((χ g : ℤ) • 𝟙 _)
  map_id _ := by
    refine (congrArg moduleHom ?_).trans (moduleHom_id L)
    exact (congrArg (fun t : ℤˣ => (t : ℤ) • 𝟙 _) (map_one χ)).trans (one_smul _ _)
  map_comp f g := by
    refine (congrArg moduleHom ?_).trans (moduleHom_comp _ _)
    refine (congrArg (fun t : ℤˣ => (t : ℤ) • 𝟙 _) (map_mul χ g f)).trans ?_
    rw [Preadditive.zsmul_comp, Category.id_comp, smul_smul, mul_comm]
    rfl

/-- The family over the nerve of a group that an action on an object gives. -/
def actionFamily {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C] (T : SingleObj G ⥤ C) :
    nerve (SingleObj G) ⟶ SimplicialNerve C where
  app d := ↾fun x => (ofNerve C).app d ((show ComposableArrows (SingleObj G) d.unop.len from x) ⋙ T)
  naturality d d' θ := by
    ext x
    exact NatTrans.naturality_apply (ofNerve C) θ
      ((show ComposableArrows (SingleObj G) d.unop.len from x) ⋙ T)

variable [Algebra ℚ k]

/-- Maps of modules with one class in the homotopy category agree on homology. -/
theorem homologyMap_eq_of_homMk {L : (semifreeModules R).Obj}
    {f f' : toDGModule (L : SemifreeModule R.1.obj) ⟶ toDGModule (L : SemifreeModule R.1.obj)}
    (h : Truncated.HomotopyCategory.homMk (nerveEdge (moduleHom (M := L) (N := L) f')).toTruncated =
      Truncated.HomotopyCategory.homMk (nerveEdge (moduleHom (M := L) (N := L) f)).toTruncated) :
    DGModule.homologyMap f = DGModule.homologyMap f' := by
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨e, he₁, he₀⟩ := (CoherentNerve.homMk_nerveEdge_eq_iff _ _).1 h
  have he := isConstantOnEdges_moduleHomologyFunctor R e
  rw [he₁, he₀, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at he
  exact congrArg ModuleCat.Hom.hom ((moduleHomologyFunctor_map_moduleHom _).symm.trans
    (he.trans (moduleHomologyFunctor_map_moduleHom _)))

variable (k) [Nontrivial k]

/-- On the ground ring minus the identity and the identity differ in homology. -/
theorem homologyMap_neg_ne : DGModule.homologyMap
    ((-1 : ℤ) • 𝟙 (SemifreeModule.unit (groundAlgebra k).obj).toDGModule) ≠
      DGModule.homologyMap (𝟙 (SemifreeModule.unit (groundAlgebra k).obj).toDGModule) := fun h => by
  refine absurd (eq_zero_of_homologyMap_unit (k := k) (n := 2) (LinearMap.ext fun c => ?_))
    two_ne_zero
  let U := (SemifreeModule.unit (groundAlgebra k).obj).toDGModule
  let A : (U ⟶ U) →+ U.homology 0 := AddMonoidHom.mk' (fun f => DGModule.homologyMap f c) (by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    intro f g
    exact congrArg QuotientAddGroup.mk (Subtype.ext rfl))
  have h' : A ((-1 : ℤ) • 𝟙 U) = A (𝟙 U) := congrArg (fun φ => φ c) h
  change A ((2 : ℤ) • 𝟙 U) = A 0
  have e : (2 : ℤ) • 𝟙 U = 𝟙 U - (-1 : ℤ) • 𝟙 U := by
    rw [neg_smul, one_smul, sub_neg_eq_add, two_smul]
  rw [e, map_sub, h', sub_self, map_zero]

/-- **A D-module on a classifying prestack that is not the pullback of one on the point**: the unit
with the action by a nontrivial character with values `1` and `-1`. -/
theorem exists_notMem_essentialImage (χ : G →* ℤˣ) {g : G} (hg : χ g ≠ 1) :
    ∃ M : (DMod (classifyingPrestack k G) : SSet.{u + 1}) _⦋0⦌,
      M ∉ (InfinityCat.essentialImage
        (underlyingPullback (deRhamMap (toPoint (classifyingPrestack k G))))).obj (op ⦋0⦌) := by
  have := HigherCat.kanComplex_nerve_of_groupoid (SingleObj G)
  obtain ⟨e, he⟩ := exists_isEquivalence_simplicialNerve_dmod_point k
  have := he.1
  have := he.2.1
  obtain ⟨Φ, hΦ⟩ := exists_iso_dmod_constantPrestack k (nerve (SingleObj G))
  let L : (semifreeModules (groundSemifree k)).Obj := SemifreeModule.unit (groundAlgebra k).obj
  let p : nerve (SingleObj G) ⟶ (DMod (point k) : SSet.{u + 1}) :=
    actionFamily (signFunctor L χ) ≫ e
  refine ⟨Φ.hom.app _ (diagramVertex p), fun hM => ?_⟩
  obtain ⟨V, f, hf⟩ := (vertex_mem_essentialImage_iff _ _).1 hM
  have := quasicategory_qcoh (deRham (classifyingPrestack k G))
  have h₁ : Φ.inv.app _ ((underlyingPullback (deRhamMap (toPoint (classifyingPrestack k G)))).app _
      V) = (constFunctor (nerve (SingleObj G)) _).app _ V :=
    (congrArg (fun φ => φ.app _ V) ((Iso.eq_comp_inv Φ).2 hΦ)).symm
  have h₂ : Φ.inv.app _ (Φ.hom.app _ (diagramVertex p)) = diagramVertex p :=
    congrArg (fun φ => φ.app _ (diagramVertex p)) Φ.hom_inv_id
  have i : hoObj ((constFunctor (nerve (SingleObj G)) _).app _ V) ≅ hoObj (diagramVertex p) :=
    eqToIso (congrArg hoObj h₁.symm) ≪≫ (hoFunctor.map Φ.inv).toFunctor.mapIso
      (@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class f).1 hf)) ≪≫ eqToIso (congrArg hoObj h₂)
  let t : L ⟶ L := moduleHom ((χ g : ℤ) • 𝟙 _)
  have h := homMk_map_eq_id_of_iso_const i (nerve.edgeMk (C := SingleObj G) (x := SingleObj.star G)
    (y := SingleObj.star G) g) ((nerveEdge t).map e)
      (congrArg (fun y => e.app _ ((ofNerve _).app (op ⦋1⦌) y)) (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
  have := faithful_mapHomotopyCategory_of_isFullyFaithful
    ((FoundationalLemmas.FullyFaithful.isFullyFaithful_iff_infinityCat _).2
      he.isFullyFaithful_mapSpace)
  have h' : Truncated.HomotopyCategory.homMk (nerveEdge t).toTruncated = 𝟙 _ :=
    (Truncated.mapHomotopyCategory ((truncation 2).map e)).map_injective
      (h.trans (CategoryTheory.Functor.map_id _ _).symm)
  have hid : nerveEdge (moduleHom (𝟙 _) : L ⟶ L) = SSet.Edge.id _ := SSet.Edge.ext
    ((congrArg (fun f => (nerveEdge f).edge) (moduleHom_id L)).trans (CoherentNerve.nerveEdge_id _))
  have hχ : (χ g : ℤ) = -1 := congrArg Units.val ((Int.units_eq_one_or (χ g)).resolve_left hg)
  refine homologyMap_neg_ne k (hχ ▸ (homologyMap_eq_of_homMk (R := groundSemifree k) (L := L)
    ?_).symm)
  rw [h', hid]
  exact (Truncated.HomotopyCategory.homMk_id _).symm

end ComplementaryLemmas.ContractiblePrestack

end

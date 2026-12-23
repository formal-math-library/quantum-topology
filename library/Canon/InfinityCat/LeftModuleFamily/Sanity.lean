import Canon.InfinityCat.LeftModules.Sanity
import Canon.Lemmas.InfinityCat.CompositeIso
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.LastVertex
import Canon.Lemmas.InfinityCat.LeftModuleFamily.Segal
import Canon.Lemmas.InfinityCat.LeftModuleFamily.UnderlyingComparison
import Canon.Lemmas.InfinityCat.LeftModuleFamily.WeakEnrichment
import Canon.Lemmas.InfinityCat.LeftModuleUnderlying
import Canon.Lemmas.InfinityCat.OrderedMonoidLeftModules
import Canon.Lemmas.InfinityCat.OrderedMonoidPart
import Canon.Lemmas.InfinityCat.TrivialModule
import Canon.Models.FurtherNotions.InfinityCat.ActionModuleFamily

/-!
# Tests for left modules in a module

Maps into the left modules in a module are the families over sets with added steps with their edges
to the algebra and to the objects.  The left modules are again a module, coCartesian fibred over
marked sets with the expected coCartesian edges, the forgetful functor keeps the objects that act,
and the left modules over the set without points are `LMod_A(M)`; every algebra is a left module
over itself.

In a category with the trivial action of a point the left modules are its objects, and families that
are no weak enrichment over the point have no left modules.  In an ordered commutative monoid `G` as
a module over itself, with the algebra of an element `a`, an object over `{1, …, n}` is a family
`(c₁, …, cₙ, x)` with `a * x ≤ x`; its two edges at `[k]` end at `k` copies of `a` and at
`(c₁, …, cₙ)`, and a point sent to the marked one takes `(c, x)` to `c * x`.  For the extended
natural numbers and `a = ∞` the element `∞` is a module and `1` is none, and `0` is one in the
numbers `0` and `1`, which are weakly enriched only.  In the types with the product, a monoid that
need not be commutative and acts on a type from the left gives a left module whose maps are the
action, with the factors in their order.
-/

namespace InfinityCat

namespace LeftModuleFamilySanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

/-- The value at a vertex of a map out of the second component of a triple. -/
theorem app_second {W A B C D : SSet.{u}} {f : W ⟶ A ⊗ (B ⊗ C)} {g : B ⟶ D} {c : W ⟶ D}
    (e : (f ≫ snd _ _ ≫ fst _ _) ≫ g = c) (y : W _⦋0⦌) :
    g.app (op ⦋0⦌) (f.app (op ⦋0⦌) y).2.1 = c.app (op ⦋0⦌) y := by
  rw [← e]
  rfl

/-! ### Maps into the left modules -/

section General

variable {V M K : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌}

/-- A family `G` of the module over the sets `g` with added steps, coCartesian on the inclusions
that keep the last vertex, with coCartesian edges `e₁` and `e₂` from its image to the algebra and to
the objects `c`. -/
def IsModuleFamily (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V)
    (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌) (g : K ⟶ NMarked.{u} Unit) (c : K ⟶ V)
    (G : NDelta.{u} 1 ⊗ K ⟶ M) (e₁ e₂ : NDelta.{u} 1 ⊗ K ⟶ (coCartesianArrows q : SSet.{u})) :
    Prop :=
  c ≫ q = g ≫ NMarked.collapse ∧
  G ≫ s = (NDelta.{u} 1 ◁ g) ≫ MonoidalClosed.uncurry (NMarked.addSteps ()) ∧
  e₁ ≫ edgeSides q = lift (G ≫ r)
    (lift ((NDelta.{u} 1 ◁ g) ≫ nervePairArrow (MarkedFin.keepSteps ()))
      (fst _ _ ≫ algebraFamily q A)) ∧
  e₂ ≫ edgeSides q = lift (G ≫ r)
    (lift ((NDelta.{u} 1 ◁ g) ≫ nervePairArrow (MarkedFin.forgetSteps ())) (snd _ _ ≫ c)) ∧
  ∀ (k : K _⦋0⦌) e, NDelta.IsLastVertexEdge e → IsCoCartesianEdge s (G.app _ (e, K.σ 0 k))

/-- A module over a symmetric monoidal infinity-category is a weak enrichment over it. -/
theorem isWeakEnrichment (h : IsCommutativeModule q s r) : IsWeakEnrichment q s r :=
  h.isWeakEnrichment

/-- The universal property, over every weak enrichment: sets with objects over them, a family of the
module over the sets with added steps, coCartesian on the inclusions that keep the last vertex, and
coCartesian edges from its image to the algebra and to the objects are one map into the left
modules. -/
theorem existsUnique_lift (hM : IsWeakEnrichment q s r) (g : K ⟶ NMarked.{u} Unit) (c : K ⟶ V)
    (G : NDelta.{u} 1 ⊗ K ⟶ M) (e₁ e₂ : NDelta.{u} 1 ⊗ K ⟶ (coCartesianArrows q : SSet.{u}))
    (hG : IsModuleFamily s r A g c G e₁ e₂) :
    ∃! h : K ⟶ leftModuleFamily q s r A, h ≫ leftModuleFamily.toBase q s r A = g ∧
      h ≫ leftModuleFamily.toAlgebra q s r A = c ∧
        (NDelta.{u} 1 ◁ h) ≫ leftModuleFamily.evaluation q s r A = lift G (lift e₁ e₂ ≫
          ((coCartesianArrows q).ι ⊗ₘ (coCartesianArrows q).ι)) := by
  obtain ⟨hc, hs, h₁, h₂, hcart⟩ := hG
  obtain ⟨h, hb, ha, he⟩ := leftModuleFamily.exists_lift hM g c G e₁ e₂ hc hs h₁ h₂ hcart
  exact ⟨h, ⟨hb, ha, he⟩, fun h' ⟨hb', ha', he'⟩ => leftModuleFamily.hom_ext
    (hb'.trans hb.symm) (ha'.trans ha.symm) (he'.trans he.symm)⟩

/-- The two maps of left modules lie over the same pointed sets. -/
theorem toAlgebra_comp_eq :
    leftModuleFamily.toAlgebra q s r A ≫ q =
      leftModuleFamily.toBase q s r A ≫ NMarked.collapse :=
  leftModuleFamily.toAlgebra_comp q s r A

/-- The family of a left module over a set lies over the set with the steps added. -/
theorem evaluation_family_comp :
    leftModuleFamily.evaluation q s r A ≫ fst _ _ ≫ s =
      (NDelta.{u} 1 ◁ leftModuleFamily.toBase q s r A) ≫
        MonoidalClosed.uncurry (NMarked.addSteps ()) :=
  leftModuleFamily.evaluation_fst_comp

/-- The family of one left module, as a map out of the intervals, lies over its set with the
steps added. -/
theorem vertex_family_comp (L : (leftModuleFamily q s r A) _⦋0⦌) :
    lift (𝟙 (NDelta.{u} 1)) (SSet.const L) ≫ leftModuleFamily.evaluation q s r A ≫ fst _ _ ≫ s =
      lift (𝟙 _) (SSet.const ((leftModuleFamily.toBase q s r A).app _ L)) ≫
        MonoidalClosed.uncurry (NMarked.addSteps ()) := by
  rw [evaluation_family_comp, ← Category.assoc]
  congr 1
  ext : 1 <;> simp

/-- The first edges of left modules. -/
noncomputable abbrev algebraEdge (q : V ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V)
    (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌) :
    NDelta.{u} 1 ⊗ leftModuleFamily q s r A ⟶ (ihom (Δ[1] : SSet.{u})).obj V :=
  leftModuleFamily.evaluation q s r A ≫ snd _ _ ≫ fst _ _

/-- The second edges of left modules. -/
noncomputable abbrev objectsEdge (q : V ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V)
    (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌) :
    NDelta.{u} 1 ⊗ leftModuleFamily q s r A ⟶ (ihom (Δ[1] : SSet.{u})).obj V :=
  leftModuleFamily.evaluation q s r A ≫ snd _ _ ≫ snd _ _

/-- The first edge of a left module goes from the image of the family to the algebra, over
keeping only the steps. -/
theorem evaluation_algebraEdge :
    algebraEdge q s r A ≫ arrowEnd V 0 = leftModuleFamily.evaluation q s r A ≫ fst _ _ ≫ r ∧
      algebraEdge q s r A ≫ arrowEnd V 1 = fst _ _ ≫ algebraFamily q A ∧
        algebraEdge q s r A ≫ (ihom (Δ[1] : SSet.{u})).map q =
          (NDelta.{u} 1 ◁ leftModuleFamily.toBase q s r A) ≫
            nervePairArrow (MarkedFin.keepSteps ()) := by
  have h := congrArg (· ≫ fst _ _)
    (leftModuleFamily.evaluation_edges (q := q) (s := s) (r := r) (A := A))
  simp only [Category.assoc, tensorHom_fst, comp_lift] at h
  replace h := h.trans (lift_fst _ _)
  have h₀ := (lift_fst _ _).symm.trans ((congrArg (· ≫ fst _ _) h).trans (lift_fst _ _))
  have h' := (lift_snd _ _).symm.trans ((congrArg (· ≫ snd _ _) h).trans (lift_snd _ _))
  have h₁ := (lift_snd _ _).symm.trans ((congrArg (· ≫ snd _ _) h').trans (lift_snd _ _))
  have h₂ := (lift_fst _ _).symm.trans ((congrArg (· ≫ fst _ _) h').trans (lift_fst _ _))
  exact ⟨h₀, h₁, h₂⟩

/-- The second edge of a left module goes from the image of the family to its objects of `q`,
over forgetting the steps. -/
theorem evaluation_objectsEdge :
    objectsEdge q s r A ≫ arrowEnd V 0 = leftModuleFamily.evaluation q s r A ≫ fst _ _ ≫ r ∧
      objectsEdge q s r A ≫ arrowEnd V 1 = snd _ _ ≫ leftModuleFamily.toAlgebra q s r A ∧
        objectsEdge q s r A ≫ (ihom (Δ[1] : SSet.{u})).map q =
          (NDelta.{u} 1 ◁ leftModuleFamily.toBase q s r A) ≫
            nervePairArrow (MarkedFin.forgetSteps ()) := by
  have h := congrArg (· ≫ snd _ _)
    (leftModuleFamily.evaluation_edges (q := q) (s := s) (r := r) (A := A))
  simp only [Category.assoc, tensorHom_snd, comp_lift] at h
  replace h := h.trans (lift_snd _ _)
  have h₀ := (lift_fst _ _).symm.trans ((congrArg (· ≫ fst _ _) h).trans (lift_fst _ _))
  have h' := (lift_snd _ _).symm.trans ((congrArg (· ≫ snd _ _) h).trans (lift_snd _ _))
  have h₁ := (lift_snd _ _).symm.trans ((congrArg (· ≫ snd _ _) h').trans (lift_snd _ _))
  have h₂ := (lift_fst _ _).symm.trans ((congrArg (· ≫ fst _ _) h').trans (lift_fst _ _))
  exact ⟨h₀, h₁, h₂⟩

/-- The edges of a left module are coCartesian. -/
theorem isCoCartesianEdge_evaluation_edges
    (z : (NDelta.{u} 1 ⊗ leftModuleFamily q s r A : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge q
        (ihomEdge ((leftModuleFamily.evaluation q s r A).app (op ⦋0⦌) z).2.1) ∧
      IsCoCartesianEdge q
        (ihomEdge ((leftModuleFamily.evaluation q s r A).app (op ⦋0⦌) z).2.2) := by
  let w := (MonoidalClosed.uncurry (leftModuleData.edges q s r A)).app (op ⦋0⦌)
    (z.1, ((leftModuleVertices q s r A).ι).app (op ⦋0⦌) z.2)
  exact ⟨(vertex_mem_fullSubcomplex_iff _).1 w.1.2, (vertex_mem_fullSubcomplex_iff _).1 w.2.2⟩

/-- The family of a left module takes the inclusions of intervals that keep the last vertex to
coCartesian edges. -/
theorem isCoCartesianEdge_evaluation_family (L : (leftModuleFamily q s r A) _⦋0⦌)
    {e : (NDelta.{u} 1) _⦋1⦌} (he : NDelta.IsLastVertexEdge e) :
    IsCoCartesianEdge s ((leftModuleFamily.evaluation q s r A).app (op ⦋1⦌)
      (e, (leftModuleFamily q s r A).σ 0 L)).1 := by
  have h := ((vertex_mem_fullSubcomplex_iff _).1 L.2).2 e he
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, NatTrans.comp_app_apply,
    lift_id_const_app_one] at h
  exact h

/-- The edge to the algebra at an interval: its source, its target and its image. -/
theorem algebraEdge_app (y : (NDelta.{u} 1 ⊗ leftModuleFamily q s r A : SSet.{u}) _⦋0⦌) :
    let z := (leftModuleFamily.evaluation q s r A).app (op ⦋0⦌) y
    V.δ 1 (ihomEdge z.2.1) = r.app (op ⦋0⦌) z.1 ∧
      V.δ 0 (ihomEdge z.2.1) = (algebraFamily q A).app (op ⦋0⦌) y.1 ∧
        q.app (op ⦋1⦌) (ihomEdge z.2.1) =
          ihomEdge ((nervePairArrow (MarkedFin.keepSteps ())).app (op ⦋0⦌)
            (y.1, (leftModuleFamily.toBase q s r A).app (op ⦋0⦌) y.2)) := by
  intro z
  obtain ⟨h₀, h₁, h₂⟩ := evaluation_algebraEdge (q := q) (s := s) (r := r) (A := A)
  exact ⟨(ihomEdge_δ_one_eq _).trans ((app_second h₀ y).trans rfl),
    (ihomEdge_δ_zero_eq _).trans ((app_second h₁ y).trans rfl),
    (ihomEdge_map_app q _).symm.trans (congrArg ihomEdge ((app_second h₂ y).trans rfl))⟩

/-- The edge to the objects at an interval: its target. -/
theorem objectsEdge_app (y : (NDelta.{u} 1 ⊗ leftModuleFamily q s r A : SSet.{u}) _⦋0⦌) :
    V.δ 0 (ihomEdge ((leftModuleFamily.evaluation q s r A).app (op ⦋0⦌) y).2.2) =
      (leftModuleFamily.toAlgebra q s r A).app (op ⦋0⦌) y.2 := by
  refine (ihomEdge_δ_zero_eq _).trans (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (evaluation_objectsEdge (q := q) (s := s) (r := r) (A := A)).2.1 (op ⦋0⦌)) y))
  rfl

/-- The left modules in a module are coCartesian fibred over the marked sets, and an edge of them is
coCartesian exactly when its objects of the module, at every interval, and its acting objects of `q`
move along coCartesian edges. -/
theorem isCoCartesianFibration_and_criterion (h : IsCommutativeModule q s r) :
    IsCoCartesianFibration (leftModuleFamily.toBase q s r A) ∧
      ∀ e, IsCoCartesianEdge (leftModuleFamily.toBase q s r A) e ↔
        (∀ k, IsCoCartesianEdge s ((leftModuleFamily.evaluation q s r A).app (op ⦋1⦌)
          ((NDelta.{u} 1).σ 0 k, e)).1) ∧
        IsCoCartesianEdge q ((leftModuleFamily.toAlgebra q s r A).app _ e) :=
  ⟨leftModuleFamily.isCoCartesianFibration_toBase A h, fun e =>
    ⟨fun he => ⟨leftModuleFamily.isCoCartesianEdge_value A h e he,
      leftModuleFamily.isCoCartesianEdge_toAlgebra A h e he⟩,
      fun he => leftModuleFamily.isCoCartesianEdge_of_components A h e he.1 he.2⟩⟩

/-- The left modules in a module over `q` are again a module over `q`. -/
theorem isCommutativeModule (h : IsCommutativeModule q s r) :
    IsCommutativeModule q (leftModuleFamily.toBase q s r A) (leftModuleFamily.toAlgebra q s r A) :=
  leftModuleFamily.isCommutativeModule A h

/-- The forgetful functor from the left modules to the module is the value at `[0]`, lies over both
structure maps and keeps coCartesian edges.  So the objects that act on a left module are those of
its underlying object. -/
theorem exists_forget (h : IsCommutativeModule q s r) :
    ∃ U : leftModuleFamily q s r A ⟶ M,
      AreNaturallyEquivalent (lift (SSet.const (NDelta.pt fun _ => ⦋0⦌)) (𝟙 _) ≫
        leftModuleFamily.evaluation q s r A ≫ fst _ _) U ∧
      U ≫ s = leftModuleFamily.toBase q s r A ∧ U ≫ r = leftModuleFamily.toAlgebra q s r A ∧
      ∀ e, IsCoCartesianEdge (leftModuleFamily.toBase q s r A) e →
        IsCoCartesianEdge s (U.app _ e) := by
  obtain ⟨U, hU⟩ := leftModuleFamily.exists_underlyingFunctor (A := A) h
  obtain ⟨H, hs, -, h₀, hc, h₁⟩ := id hU
  have hi := h.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  refine ⟨U, ⟨H, h₀, h₁, CatTransfer.isInvertibleTransformation_of_isVerticalHomotopy ⟨hs, hc⟩⟩,
    hU.comp_base, hU.comp_algebra, fun e he => h₁ ▸ isCoCartesianEdge_app_end hi H e ?_ hc⟩
  rw [h₀]
  refine (congrArg (IsCoCartesianEdge s) ?_).mp
    (leftModuleFamily.isCoCartesianEdge_value A h e he (NDelta.pt fun _ => ⦋0⦌))
  exact congrArg (fun z => (leftModuleFamily.value q s r A).app _ (z, e)) (const_app_one
    (A := (leftModuleFamily q s r A : SSet.{u})) (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌) e).symm

end General

/-! ### The left modules over the set without points -/

section Fibre

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- **The objects over the set without points are the left modules**: the infinity-category
`LMod_A(M)`, of the left tensored infinity-category that underlies the module, is equivalent to the
fibre over this set, and a left module has the same family on both sides. -/
theorem exists_isEquivalence_leftModulesOver (h : IsCommutativeModule q s r)
    (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌) :
    ∃ Φ : leftModulesOver (associativeMonoidal q)
        (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) A ⟶
          (fibre (leftModuleFamily.toBase q s r A) (NMarked.pt 0) : SSet.{u}),
      IsEquivalence Φ ∧ ∀ μ,
        lift (𝟙 _) (SSet.const (Φ.app (op ⦋0⦌) μ).1) ≫
          leftModuleFamily.evaluation q s r A ≫ fst _ _ =
            (homVertexEquiv (NDelta.{u} 1) _).symm μ.1.1 ≫ pullback.fst _ _ := by
  obtain ⟨Ψ, H, hH₀, hH₁, hHr, hH⟩ := leftModuleFamily.exists_toRestricted A h
  obtain ⟨Φ, hΦv, hΦa⟩ := leftModuleFamily.exists_fromRestricted A h
  have := (leftModuleFamily.isCoCartesianFibration_toBase A h).1
  have := quasicategory_fibre (leftModuleFamily.toBase q s r A) (NMarked.pt 0)
  have := h.isLeftTensored.isIsofibration.2.2.1
  have hL : Quasicategory (leftModuleFamily.restrictedModules A h) :=
    quasicategory_leftModulesOver (leftModuleFamily.restrictionMap h) A
  refine ⟨Φ, ⟨hL, inferInstance, Ψ,
    leftModuleFamily.areNaturallyEquivalent_fromRestricted_toRestricted A h hH₀ hH₁ hHr hH hΦv hΦa,
    (leftModuleFamily.areNaturallyEquivalent_toRestricted_fromRestricted
      A h hH₀ hH₁ hHr hH hΦv hΦa).symm⟩, fun μ => ?_⟩
  have h₁ := congrArg (lift (𝟙 _) (SSet.const μ) ≫ · ≫ pullback.fst _ _) hΦv
  have h₂ := homVertexEquiv_symm_app_eq_lift_comp_uncurry
    (leftModulesOverIncl (associativeMonoidal q) (leftModuleFamily.restrictionMap h) A) μ
  refine Eq.trans ?_ (h₁.trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst _ _) h₂.symm)))
  simp only [Category.assoc, pullback.lift_fst]
  rw [lift_whiskerLeft_assoc, lift_whiskerLeft_assoc, const_comp, const_comp]
  rfl

/-- Example: every algebra `A` of a symmetric monoidal infinity-category is a left module over
itself, in the infinity-category as a module over itself.  The family is that of `A` over the
intervals with a last step added, so that `A` acts by its multiplication. -/
theorem exists_regular (hq : IsSymmetricMonoidal q)
    (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌) :
    ∃ L : (leftModuleFamily q (selfModule.toBase q) (selfModule.toAlgebra q) A) _⦋0⦌,
      (leftModuleFamily.toBase _ _ _ _).app _ L = NMarked.pt 0 ∧
        lift (𝟙 _) (SSet.const L) ≫ leftModuleFamily.evaluation _ _ _ _ ≫ fst _ _ ≫
          selfModule.arrow q ≫ arrowEnd V 0 = NDelta.addMarked ≫ algebraFamily q A := by
  have h := FurtherNotions.isCommutativeModule_selfModule hq
  have : IsDeltaMonoidal 1 (associativeMonoidal q) := h.isLeftTensored.isDeltaMonoidal
  obtain ⟨F, hF, rfl⟩ := exists_deltaAlgVertex_eq A
  obtain ⟨Φ, -, hΦ⟩ := exists_isEquivalence_leftModulesOver h (deltaAlgVertex hF)
  obtain ⟨N, hN, hs, -⟩ := LeftModuleObjectSanity.exists_regular_module hF
  obtain ⟨e, he, ha⟩ := Checks.SelfModuleActions.exists_iso_selfTensored hq.isCoCartesianFibration
  have hend : ∀ i, e.hom ≫ pullback.fst _ _ ≫ selfModule.arrow q ≫ arrowEnd V i =
      ((selfTensored (associativeMonoidal q)).ι ≫ arrowEnd _ i) ≫ pullback.fst _ _ := fun i => by
    rw [reassoc_of% ha, map_arrowEnd, Category.assoc]
  have hr : e.hom ≫ commutativeModuleRestrictionToMonoidal q _ _ h.comp_eq =
      selfTensored.toOperad (associativeMonoidal q) :=
    pullback.hom_ext
      (((Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·) (pullback.lift_fst _ _ _))).trans
        (hend 1))
      (((Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·) (pullback.lift_snd _ _ _))).trans he)
  have hNr : (N ≫ e.hom) ≫ commutativeModuleRestrictionToMonoidal q _ _ h.comp_eq = F := by
    rw [Category.assoc, hr]
    exact hN.comp_toOperad
  have hmod : IsLeftModule (associativeMonoidal q)
      (commutativeModuleRestrictionToMonoidal q _ _ h.comp_eq) (N ≫ e.hom) := by
    refine ⟨hNr.symm ▸ hF, fun x hx => ?_⟩
    rw [show commutativeModuleRestrictionToMonoidal q _ _ h.comp_eq ≫ associativeMonoidal q =
      pullback.snd _ _ from pullback.lift_snd _ _ _]
    exact (hN.isCoCartesianEdge x hx).map_iso_over e he
  obtain ⟨μ, hμ⟩ := (LeftModulesSanity.homVertexEquiv_mem_leftModules_iff _ _ _).2 hmod
  obtain ⟨ν, hν⟩ := (LeftModulesSanity.exists_leftModulesOver_iff _ _ (deltaAlgVertex hF) μ).2
    (Subtype.ext ((LeftModulesSanity.leftModulesToAlgebras_app _ _ _ μ hμ).trans
      (congrArg (homVertexEquiv _ _) hNr)))
  refine ⟨(Φ.app _ ν).1, (vertex_mem_fibre_iff _ _ _).1 (Φ.app _ ν).2, ?_⟩
  have := congrArg (· ≫ selfModule.arrow q ≫ arrowEnd V 0) (hΦ ν)
  simp only [Category.assoc] at this
  refine this.trans ?_
  rw [hν, hμ, Equiv.symm_apply_apply, Category.assoc, hend, ← Category.assoc]
  refine ((congrArg (· ≫ pullback.fst _ _) hs).trans (Category.assoc _ _ _)).trans ?_
  exact congrArg (NDelta.addMarked ≫ · ≫ pullback.fst _ _) (Equiv.symm_apply_apply _ _).symm

end Fibre

/-! ### A category with the trivial action -/

/-- The interval `[k]` as an object of the base. -/
abbrev interval (k : ℕ) : (DeltaN.{u} 1)ᵒᵖ :=
  op (DeltaN.of fun _ : Fin 1 => ⦋k⦌)

section Trivial

variable {D : Type u} [Category.{0} D]

/-- A coCartesian edge for the projection of a product of categories has an isomorphism as its
second component. -/
theorem isIso_snd_of_isCoCartesianEdge {B : Type u} [Category.{0} B] {x y : B × D} (f : x ⟶ y)
    (hf : IsCoCartesianEdge (nerveMap (CategoryTheory.Prod.fst B D)) (ComposableArrows.mk₁ f)) :
    IsIso f.2 := by
  have h := (isCoCartesianEdge_nerveMap_mk₁_iff _ f).1 hf
  obtain ⟨l, ⟨hl₁, hl⟩, -⟩ := h (z := (y.1, x.2)) (f.1, 𝟙 _) (𝟙 _) (Category.comp_id _)
  have hl₂ : f.2 ≫ l.2 = 𝟙 _ := congrArg Prod.snd hl
  refine ⟨l.2, hl₂, ?_⟩
  exact congrArg Prod.snd ((h (z := y) f (𝟙 _) (Category.comp_id _)).unique
    (y₁ := (𝟙 _, l.2 ≫ f.2)) (y₂ := 𝟙 y)
    ⟨rfl, Prod.ext (Category.comp_id _) (by
      change f.2 ≫ l.2 ≫ f.2 = f.2
      rw [← Category.assoc, hl₂, Category.id_comp])⟩ ⟨rfl, Category.comp_id _⟩)

/-- In a category `D` with the trivial action of a point, a left module is an object of `D`: its
family is, up to isomorphism, the same object at every interval. -/
theorem nonempty_iso_of_trivial (A : (algebraObjects (associativeMonoidal (𝟙 NFin.{u}))) _⦋0⦌)
    (L : (leftModuleFamily (𝟙 NFin.{u}) (TrivialModule.toBase D)
      (TrivialModule.toAlgebra D) A) _⦋0⦌) (k : ℕ) :
    let x (j : ℕ) : D := (nerveEquiv ((leftModuleFamily.evaluation _ _ _ A).app (op ⦋0⦌)
      ((nerveEquiv.symm (interval j) : (NDelta.{u} 1) _⦋0⦌), L)).1).2
    Nonempty (x k ≅ x 0) := by
  intro x
  let φ : interval.{u} k ⟶ interval 0 :=
    Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k)
  have hφ : NDelta.IsLastVertexEdge (ComposableArrows.mk₁ φ : (NDelta.{u} 1) _⦋1⦌) :=
    ⟨fun i j => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl, rfl⟩
  let F := leftModuleFamily.evaluation (𝟙 NFin.{u}) (TrivialModule.toBase D)
    (TrivialModule.toAlgebra D) A ≫ fst _ _
  let e : (NDelta.{u} 1 ⊗ leftModuleFamily (𝟙 NFin.{u}) (TrivialModule.toBase D)
      (TrivialModule.toAlgebra D) A : SSet.{u}) _⦋1⦌ :=
    (ComposableArrows.mk₁ φ, (leftModuleFamily _ _ _ A).σ 0 L)
  have hc : IsCoCartesianEdge _ (F.app _ e) := isCoCartesianEdge_evaluation_family L hφ
  have h₁ := δ_naturality_apply F 1 e
  have h₀ := δ_naturality_apply F 0 e
  generalize F.app _ e = E at hc h₁ h₀
  obtain ⟨y, z, f, rfl⟩ := ComposableArrows.mk₁_surjective E
  have := isIso_snd_of_isCoCartesianEdge f hc
  have hk : x k = y.2 := by
    refine congrArg (fun v => (nerveEquiv v).2) ((congrArg (F.app _) (Prod.ext ?_ ?_)).trans h₁)
    exacts [ComposableArrows.ext₀ rfl, (δ_comp_σ_succ_apply 0 L).symm]
  have hz : x 0 = z.2 := by
    refine congrArg (fun v => (nerveEquiv v).2) ((congrArg (F.app _) (Prod.ext ?_ ?_)).trans h₀)
    exacts [ComposableArrows.ext₀ rfl, (δ_comp_σ_self_apply 0 L).symm]
  rw [hk, hz]
  exact ⟨asIso f.2⟩

/-- Over the point an algebra is the cut map. -/
theorem algebraFamily_point (A : (algebraObjects (associativeMonoidal (𝟙 NFin.{u}))) _⦋0⦌) :
    algebraFamily (𝟙 NFin.{u}) A = NDelta.cut 1 := by
  have h : ((homVertexEquiv (NDelta.{u} 1)
      (associativeMonoidalTotal (𝟙 NFin.{u}))).symm A.1) ≫
        associativeMonoidal (𝟙 NFin.{u}) = 𝟙 _ := by
    obtain ⟨f, hf⟩ := A.2.1
    rw [← homVertexEquiv_symm_map_app, ← hf]
    refine (Equiv.symm_apply_eq _).2 ?_
    simp [Subsingleton.elim f (𝟙 _)]
  have e : (pullback.fst (𝟙 NFin.{u}) (NDelta.cut 1) : associativeMonoidalTotal (𝟙 NFin) ⟶ _) =
      associativeMonoidal (𝟙 NFin.{u}) ≫ NDelta.cut 1 :=
    (Category.comp_id _).symm.trans pullback.condition
  rw [algebraFamily, e, reassoc_of% h]

/-- Conversely every object of `D` is a left module, with the same object at every interval. -/
theorem exists_leftModule_trivial {D : Type u} [Category.{0} D]
    (A : (algebraObjects (associativeMonoidal (𝟙 NFin.{u}))) _⦋0⦌) (d : D) :
    ∃ L : (leftModuleFamily (𝟙 NFin.{u}) (TrivialModule.toBase D)
      (TrivialModule.toAlgebra D) A) _⦋0⦌,
        (leftModuleFamily.toBase _ _ _ _).app _ L = NMarked.pt 0 ∧
        ∀ k, (nerveEquiv ((leftModuleFamily.evaluation _ _ _ _).app (op ⦋0⦌)
          ((nerveEquiv.symm (interval k) : (NDelta.{u} 1) _⦋0⦌), L)).1).2 = d := by
  let T : MarkedFin.{u} Unit × (DeltaN.{u} 1)ᵒᵖ ⥤ MarkedFin.{u} Unit × D :=
    Functor.prod' (MarkedFin.addSteps ()) ((Functor.const _).obj d)
  have hr : ∀ {F F' : MarkedFin.{u} Unit × (DeltaN.{u} 1)ᵒᵖ ⥤ FinPtd.{u}} (α : F ⟶ F'),
      Subcomplex.range (nervePairArrow α) ≤ coCartesianArrows (𝟙 NFin.{u}) := fun _ =>
    range_le_fullSubcomplex _ fun _ => isCoCartesianEdge_id _
  have hq : (ihom (Δ[1] : SSet.{u})).map (𝟙 NFin.{u}) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
  have hends : ∀ {F' : MarkedFin.{u} Unit × (DeltaN.{u} 1)ᵒᵖ ⥤ FinPtd.{u}}
      (α : MarkedFin.addSteps () ⋙ MarkedFin.collapse ⟶ F')
      {c : NDelta.{u} 1 ⊗ NMarked.{u} Unit ⟶ NFin.{u}}, nervePairMap F' = c →
      nervePairArrow α ≫ lift (arrowEnd NFin.{u} 0)
        (lift ((ihom (Δ[1] : SSet.{u})).map (𝟙 NFin.{u})) (arrowEnd NFin.{u} 1)) =
        lift (nervePairMap T ≫ TrivialModule.toAlgebra D)
          (lift ((NDelta.{u} 1 ◁ 𝟙 (NMarked.{u} Unit)) ≫ nervePairArrow α) c) := fun α _ hc =>
    (comp_lift _ _ _).trans (congrArg₂ lift (nervePairArrow_arrowEnd_zero α)
      ((comp_lift _ _ _).trans (congrArg₂ lift
        ((congrArg (nervePairArrow α ≫ ·) hq).trans ((Category.comp_id _).trans
          ((congrArg (· ≫ nervePairArrow α) (MonoidalCategory.whiskerLeft_id _ _)).trans
            (Category.id_comp _)).symm)) ((nervePairArrow_arrowEnd_one α).trans hc))))
  obtain ⟨h, hb, -, he⟩ := leftModuleFamily.exists_lift (A := A)
    (TrivialModule.isCommutativeModule D).isWeakEnrichment (𝟙 (NMarked.{u} Unit))
    NMarked.collapse (nervePairMap T)
    (Subcomplex.lift _ (hr (MarkedFin.keepSteps ())))
    (Subcomplex.lift _ (hr (MarkedFin.forgetSteps ())))
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (by rw [leftModuleFamily.uncurry_addSteps, MonoidalCategory.whiskerLeft_id]; rfl)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Subcomplex.lift_ι _ (hr _))).trans
      (hends _ (by
        rw [algebraFamily_point]
        exact congrArg (fst _ _ ≫ ·) NMarked.cut_collapse))))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Subcomplex.lift_ι _ (hr _))).trans
      (hends _ rfl)))
    (fun k e _ => TrivialModule.isCoCartesianEdge_of_degenerate _ (nerveEquiv.symm d) rfl)
  refine ⟨h.app _ (NMarked.pt 0), ?_, fun k => ?_⟩
  · exact congrArg (fun φ : NMarked.{u} Unit ⟶ NMarked Unit => φ.app _ (NMarked.pt 0)) hb
  · exact congrArg (fun φ : NDelta.{u} 1 ⊗ NMarked.{u} Unit ⟶ _ =>
      (nerveEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm (interval k), NMarked.pt 0)).1).2) he

end Trivial

/-! ### Only weak enrichments have left modules -/

/-- Pointed maps out of `{*, 1}`, over the sets with a marked point. -/
abbrev pointedMaps : MarkedFin.{u} Unit ⥤ Type u :=
  MarkedFin.collapse ⋙ ElementsModule.pointMaps

/-- The objects must be pairs: the pointed maps out of `{*, 1}` have two objects over `{1}` and one
over the empty set, so that they are no weak enrichment over the point, and they have no left
modules. -/
theorem isEmpty_leftModules_pointedMaps
    (A : (algebraObjects (associativeMonoidal (𝟙 NFin.{u}))) _⦋0⦌) :
    IsEmpty ((leftModuleFamily (𝟙 NFin.{u}) (nerveMap (CategoryOfElements.π pointedMaps))
      (nerveMap (CategoryOfElements.π pointedMaps ⋙ MarkedFin.collapse)) A) _⦋0⦌) := by
  refine ⟨fun L => ?_⟩
  obtain ⟨h, -, -, hin, -⟩ := ((vertex_mem_fullSubcomplex_iff _).1 L.2).1
  let N := nerve pointedMaps.{u}.Elements
  let s : N ⟶ NMarked.{u} Unit := nerveMap (CategoryOfElements.π pointedMaps)
  let g := (NMarked.forgetEdge.{u} Unit 1).edge
  let x (a : pointedMaps.obj (MarkedFin.of.{u} 1)) : N _⦋0⦌ := nerveEquiv.symm ⟨MarkedFin.of 1, a⟩
  have key : ∀ a, ∃ e : N _⦋1⦌, N.δ 1 e = x a ∧ s.app _ e = g ∧
      SSet.IsCartesianEdge (pullback.lift _ _ h) e := fun a =>
    let ⟨e, h₁, h₂, _, _, h₃⟩ := hin (x a) g (NMarked.isInertEdge_forgetEdge 1)
      ((NMarked.forgetEdge.{u} Unit 1).src_eq.trans (ComposableArrows.ext₀ rfl))
    ⟨e, h₁, h₂, (isCartesianEdge_iff_isCoCartesianEdge_op e).2 h₃⟩
  obtain ⟨e, h₁, hs, he⟩ := key (ULift.up fun _ => none)
  obtain ⟨e', h₁', hs', he'⟩ := key (ULift.up fun _ => some (0 : Fin 1))
  have : Subsingleton (pointedMaps.obj (MarkedFin.of.{u} 0)) :=
    inferInstanceAs (Subsingleton (ULift.{u} (Fin 1 → Option (Fin 0))))
  have hend : ∀ v : N _⦋0⦌, s.app _ v = NMarked.pt 0 → v = nerveEquiv.symm
      (pointedMaps.{u}.elementsMk (MarkedFin.of 0) (ULift.up fun _ => none)) := fun v hv => by
    obtain ⟨⟨B, b⟩, rfl⟩ := nerveEquiv.symm.surjective v
    obtain rfl : B = MarkedFin.of 0 := congrArg nerveEquiv hv
    exact congrArg (fun c => nerveEquiv.symm (pointedMaps.{u}.elementsMk _ c))
      (Subsingleton.elim _ _)
  have h₀ : ∀ i : N _⦋1⦌, s.app _ i = g → s.app _ (N.δ 0 i) = NMarked.pt 0 := fun i hi =>
    (δ_naturality_apply s 0 i).trans ((congrArg _ hi).trans (NMarked.forgetEdge Unit 1).tgt_eq)
  let p := pullback.lift _ _ h
  have hsnd : ∀ {d} (y : N.obj d), (pullback.snd (𝟙 NFin.{u}) NMarked.collapse).app _ (p.app _ y) =
      s.app _ y := fun y => congrArg (fun φ : N ⟶ _ => φ.app _ y) (pullback.lift_snd _ _ h)
  have hfst : ∀ {d} (y : N.obj d), (pullback.fst (𝟙 NFin.{u}) NMarked.collapse).app _ (p.app _ y) =
      NMarked.collapse.app _ (s.app _ y) := fun y =>
    congrArg (fun φ : N ⟶ _ => φ.app _ y) (pullback.lift_fst _ _ h)
  have hp : p.app _ e' = p.app _ e :=
    app_ext_of_isPullback (IsPullback.of_hasPullback _ _)
      (by rw [hfst, hfst, hs, hs']) (by rw [hsnd, hsnd, hs, hs'])
  obtain ⟨σ, hσ₀, hσ₁, hσ⟩ := IsCartesianEdge.exists_two_simplex he e'
    ((hend _ (h₀ e' hs')).trans (hend _ (h₀ e hs)).symm)
    ((pullback (𝟙 NFin.{u}) NMarked.collapse).σ 0 (p.app _ e))
    (δ_comp_σ_self_apply (0 : Fin 2) _) ((δ_comp_σ_succ_apply (0 : Fin 2) _).trans hp.symm)
  have hσs : s.app _ (N.δ 2 σ) = (NMarked.{u} Unit).σ 0 (NMarked.pt 1) := by
    rw [← hsnd, δ_naturality_apply, hσ]
    refine (congrArg _ (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1))
      (by decide) _)).trans ?_
    rw [σ_naturality_apply]
    refine congrArg ((NMarked.{u} Unit).σ 0) ((δ_naturality_apply _ 1 _).trans ?_)
    rw [hsnd, hs]
    exact (NMarked.forgetEdge.{u} Unit 1).src_eq
  have hx : N.δ 1 (N.δ 2 σ) = x (ULift.up fun _ => some (0 : Fin 1)) := by
    rw [← h₁', ← hσ₁]
    exact δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl σ
  have hy : N.δ 0 (N.δ 2 σ) = x (ULift.up fun _ => none) := by
    rw [← h₁, ← hσ₀]
    exact δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ
  generalize N.δ 2 σ = ε at hσs hx hy
  obtain ⟨y, z, f, rfl⟩ := ComposableArrows.mk₁_surjective ε
  obtain rfl : y = pointedMaps.{u}.elementsMk (MarkedFin.of 1)
      (ULift.up fun _ => some (0 : Fin 1)) := congrArg nerveEquiv hx
  obtain rfl : z = pointedMaps.{u}.elementsMk (MarkedFin.of 1) (ULift.up fun _ => none) :=
    congrArg nerveEquiv hy
  have hf : f.1 = 𝟙 (MarkedFin.of.{u} 1) :=
    eq_of_heq (congr_arg_heq (fun t : ComposableArrows (MarkedFin.{u} Unit) 1 => t.hom)
      ((nerveMap_app_mk₁ (CategoryOfElements.π pointedMaps) f).symm.trans hσs))
  have := congrArg (fun t : ULift.{u} (Fin 1 → Option (Fin 1)) => t.down 0)
    ((congrArg (fun φ => pointedMaps.{u}.map φ (ULift.up fun _ => some (0 : Fin 1))) hf).symm.trans
      f.2)
  exact Option.some_ne_none (0 : Fin 1) this

/-- The objects `true` and `false` over the empty set, and only `true` over the other sets. -/
abbrev somePairs : ObjectProperty (MarkedFin.{0} Unit × Discrete Bool) :=
  fun x => x.1.card = 0 ∨ x.2 = ⟨true⟩

/-- Every pair must occur: over `{1}` no object goes to `false`, so that these objects are no weak
enrichment over the point, and they have no left modules. -/
theorem isEmpty_leftModules_somePairs
    (A : (algebraObjects (associativeMonoidal (𝟙 NFin.{0}))) _⦋0⦌) :
    IsEmpty ((leftModuleFamily (𝟙 NFin.{0}) (nerveMap (somePairs.ι ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (somePairs.ι ⋙ CategoryTheory.Prod.fst _ _ ⋙ MarkedFin.collapse)) A) _⦋0⦌) := by
  refine ⟨fun L => ?_⟩
  obtain ⟨-, -, -, -, h⟩ := ((vertex_mem_fullSubcomplex_iff _).1 L.2).1
  obtain ⟨e, h₁, h₀, -⟩ := h 1 (NFin.pt 1) (nerveEquiv.symm ⟨(MarkedFin.of 0, ⟨false⟩), .inl rfl⟩)
    rfl (ComposableArrows.ext₀ rfl)
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain rfl : y = ⟨(MarkedFin.of 0, ⟨false⟩), .inl rfl⟩ := congrArg nerveEquiv h₀
  obtain hx | hx := x.2
  · exact zero_ne_one (hx.symm.trans (congrArg (fun v => (nerveEquiv v).card) h₁))
  · exact Bool.false_ne_true ((Discrete.eq_of_hom f.hom.2).symm.trans (congrArg Discrete.as hx))

/-- The objects `0 ≤ 1` over the set without points, and only `0` over the other sets. -/
abbrev lowPairs : ObjectProperty (MarkedFin.{0} Unit × Fin 2) :=
  fun x => x.1.card = 0 ∨ x.2 = 0

/-- The object over `{1}` with `n` objects of `q` and `x` must go to `x` along a coCartesian edge:
over `{1}` only `0` occurs, which goes to `1`, but not so, and there are no left modules. -/
theorem isEmpty_leftModules_lowPairs
    (A : (algebraObjects (associativeMonoidal (𝟙 NFin.{0}))) _⦋0⦌) :
    IsEmpty ((leftModuleFamily (𝟙 NFin.{0}) (nerveMap (lowPairs.ι ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (lowPairs.ι ⋙ CategoryTheory.Prod.fst _ _ ⋙ MarkedFin.collapse)) A) _⦋0⦌) := by
  refine ⟨fun L => ?_⟩
  obtain ⟨-, -, -, -, h⟩ := ((vertex_mem_fullSubcomplex_iff _).1 L.2).1
  obtain ⟨e, h₁, h₀, -, he⟩ := h 1 (NFin.pt 1) (nerveEquiv.symm ⟨(MarkedFin.of 0, 1), .inl rfl⟩)
    rfl (ComposableArrows.ext₀ rfl)
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain rfl : y = ⟨(MarkedFin.of 0, 1), .inl rfl⟩ := congrArg nerveEquiv h₀
  have hx : x.1.2 = 0 := x.2.resolve_left fun hx =>
    zero_ne_one (hx.symm.trans (congrArg (fun v => (nerveEquiv v).card) h₁))
  obtain ⟨g, -⟩ := ((isCoCartesianEdge_nerveMap_mk₁_iff _ f).1 he
    (z := ⟨(MarkedFin.of 0, 0), .inl rfl⟩) (ObjectProperty.homMk (f.hom.1, eqToHom hx)) (𝟙 _)
      (Category.comp_id _)).exists
  exact absurd (leOfHom g.hom.2) (by decide)

/-- The objects over a set are to form an infinity-category: the horn `Λ[2, 1]` is none, and with
nothing acting on it there are no left modules. -/
theorem isEmpty_leftModules_horn
    (A : (algebraObjects (associativeMonoidal (𝟙 NFin.{0}))) _⦋0⦌) :
    IsEmpty ((leftModuleFamily (𝟙 NFin.{0}) (fst (NMarked.{0} Unit) (Λ[2, 1] : SSet.{0}))
      (fst _ _ ≫ NMarked.collapse) A) _⦋0⦌) := by
  refine ⟨fun L => ?_⟩
  obtain ⟨-, -, ⟨h, -⟩, -⟩ := ((vertex_mem_fullSubcomplex_iff _).1 L.2).1
  obtain ⟨σ, hσ⟩ := h.hornFilling (i := (1 : Fin 3)) (by decide) (by decide)
    (lift (SSet.const (NMarked.pt 0)) (𝟙 _))
  exact horn_two_one_ι_comp_ne_id (σ ≫ snd _ _) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ snd _ _) hσ.symm).trans (lift_snd _ _)))

/-! ### An ordered commutative monoid -/

section Example

open OrderedMonoidModule

variable {G : Type u} [CommMonoid G] [PartialOrder G] [MulLeftMono G] {a : G} (h₁ : 1 ≤ a)
  (h₂ : a * a ≤ a)

/-- The left modules over `a` in `G` as a module over itself. -/
noncomputable abbrev orderedFamily : SSet.{u} :=
  leftModuleFamily (proj G) (OrderedMonoidModule.toBase G) (toAlgebra G) (algebraVertex h₁ h₂)

/-- The family of a left module at the interval `[k]`. -/
noncomputable abbrev familyAt (L : (orderedFamily h₁ h₂) _⦋0⦌) (X : (DeltaN.{u} 1)ᵒᵖ) :
    (nerve (OrderedElements (OrderedMonoidModule.actionFunctor G))) _⦋0⦌ :=
  ((leftModuleFamily.evaluation (proj G) (OrderedMonoidModule.toBase G) (toAlgebra G)
    (algebraVertex h₁ h₂)).app (op ⦋0⦌) ((nerveEquiv.symm X : (NDelta.{u} 1) _⦋0⦌), L)).1

/-- The left module `L` is over `{1, …, n}`, and its family at `[0]` is `w = (c₁, …, cₙ, x)`. -/
def HasFamily (n : ℕ) (L : (orderedFamily h₁ h₂) _⦋0⦌)
    (w : (OrderedMonoidModule.actionFunctor G).obj (MarkedFin.of.{u} n)) : Prop :=
  (leftModuleFamily.toBase _ _ _ _).app _ L = NMarked.pt n ∧
    familyAt h₁ h₂ L (interval 0) = nerveEquiv.symm
      ⟨(MarkedFin.addSteps ()).obj (MarkedFin.of n, interval 0), stepsFamily a _ w⟩

omit [CommMonoid G] [PartialOrder G] [MulLeftMono G] in
/-- The value of a composite at an edge. -/
theorem app_app_of_comp_eq_edge {K X Y : SSet.{u}} {b : X ⟶ Y} {f : K ⟶ X} {c : K ⟶ Y}
    (e : f ≫ b = c) (k : K _⦋1⦌) : b.app (op ⦋1⦌) (f.app (op ⦋1⦌) k) = c.app (op ⦋1⦌) k := by
  rw [← e]
  rfl

omit [PartialOrder G] [MulLeftMono G] in
/-- Keeping the second block keeps its elements. -/
theorem prod_sndPart {m k : ℕ} (b : Fin (m + k) → G) (j : Fin k) :
    ∏ i with MarkedPos.sndPart m k i = some j, b i = b (Fin.natAdd m j) := by
  refine Finset.prod_eq_single_of_mem _
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.addCases_right _⟩) fun i hi hne => ?_
  induction i using Fin.addCases with
  | left i =>
    exact absurd ((Fin.addCases_left _).symm.trans (Finset.mem_filter.1 hi).2)
      (Option.some_ne_none j).symm
  | right i =>
    exact absurd (Option.some.inj ((Fin.addCases_right _).symm.trans (Finset.mem_filter.1 hi).2))
      fun e => hne (congrArg (Fin.natAdd m) e)

omit [PartialOrder G] [MulLeftMono G] in
/-- Sending all the steps to the marked point multiplies them into the marked entry. -/
theorem prod_keepMap_marked {m k k' : ℕ} (h : Fin k → MarkedPos Unit k')
    (hh : ∀ i, h i = MarkedPos.marked ()) (b : Fin (m + k + 1) → G) :
    ∏ i with MarkedPos.keepMap (MarkedPos.sumMap () MarkedPos.elem h) i =
        some (Fin.last (m + k')), b i =
      (∏ i : Fin k, b (Fin.natAdd m i).castSucc) * b (Fin.last _) := by
  have hf : ∀ i : Fin m, (Fin.castAdd k' i).castSucc ≠ Fin.last (m + k') :=
    fun i => (Fin.castSucc_lt_last _).ne
  rw [Finset.prod_filter, Fin.prod_univ_castSucc, Fin.prod_univ_add]
  simp only [MarkedPos.keepMap, MarkedPos.sumMap, Fin.lastCases_last, Fin.lastCases_castSucc,
    Fin.addCases_left, Fin.addCases_right, hh]
  refine congrArg₂ (· * ·) ?_ (if_pos trivial)
  rw [Finset.prod_eq_one (f := fun i : Fin m => if ((MarkedPos.elem i).mapElem
    (Fin.castAdd k')).keep = some (Fin.last (m + k')) then b (Fin.castAdd k i).castSucc else 1)
    fun i _ => if_neg fun e => hf i (Option.some.inj e), one_mul]
  exact Finset.prod_congr rfl fun i _ => if_pos rfl

/-- A left module over `{1, …, n}` whose family at `[0]` is `(c, x)` has `a * x ≤ x`. -/
theorem mul_le_of_leftModule (n : ℕ) (L : (orderedFamily h₁ h₂) _⦋0⦌)
    (w : (OrderedMonoidModule.actionFunctor G).obj (MarkedFin.of.{u} n))
    (h : HasFamily h₁ h₂ n L w) : a * w (Fin.last n) ≤ w (Fin.last n) := by
  obtain ⟨hL, hw⟩ := h
  let B : (DeltaN.{u} 1)ᵒᵖ ⥤ MarkedFin.{u} Unit :=
    Functor.prod' ((Functor.const _).obj (MarkedFin.of n)) (𝟭 _) ⋙ MarkedFin.addSteps ()
  let Γ : nerve (DeltaN.{u} 1)ᵒᵖ ⟶ nerve (OrderedElements (OrderedMonoidModule.actionFunctor G)) :=
    lift (𝟙 (NDelta.{u} 1)) (SSet.const L) ≫
      leftModuleFamily.evaluation _ _ _ _ ≫ fst _ _
  have hΓ : Γ ≫ OrderedMonoidModule.toBase G = nerveMap B := by
    refine ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (vertex_family_comp L))).trans ?_
    rw [hL, leftModuleFamily.uncurry_addSteps]
    rfl
  obtain ⟨v, hv, hΦ⟩ := OrderedElements.exists_eq_lift _ B (functorOfNerveMap Γ)
    (NerveCone.nerveMap_injective
      ((congrArg (· ≫ OrderedMonoidModule.toBase G) (nerveMap_functorOfNerveMap Γ)).trans hΓ))
  have hval : ∀ X, familyAt h₁ h₂ L X =
      nerveEquiv.symm (⟨B.obj X, v X⟩ : OrderedElements _) := fun X => by
    refine Eq.trans ?_ (congrArg (fun Φ : (DeltaN.{u} 1)ᵒᵖ ⥤ OrderedElements _ =>
      nerveEquiv.symm (Φ.obj X)) hΦ)
    refine (nerveEquiv.symm_apply_apply _).symm.trans (congrArg _ (congrArg nerveEquiv ?_))
    exact congrArg (fun l => ((leftModuleFamily.evaluation _ _ _ _).app (op ⦋0⦌)
      ((nerveEquiv.symm X : (NDelta.{u} 1) _⦋0⦌), l)).1) (const_app_vertex L
        (show (NDelta.{u} 1) _⦋0⦌ from nerveEquiv.symm X)).symm
  have h0 : v (interval 0) = stepsFamily a _ w :=
    OrderedElements.val_injective _ (nerveEquiv.symm.injective ((hval _).symm.trans hw))
  have hslot : ∀ (X : (DeltaN.{u} 1)ᵒᵖ) (j : Fin (MarkedFin.cut.obj X).card),
      v X (Fin.natAdd n j).castSucc = a := fun X j => by
    let y : (NDelta.{u} 1 ⊗ orderedFamily h₁ h₂ : SSet.{u}) _⦋0⦌ := (nerveEquiv.symm X, L)
    obtain ⟨e₁, e₀, eq⟩ := algebraEdge_app y
    have hco := (isCoCartesianEdge_evaluation_edges y).1
    generalize hE : ihomEdge _ = E at e₁ e₀ eq hco
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective E
    obtain rfl : x = (OrderedElementsModule.toOrdered
        (OrderedMonoidModule.forgetMap G)).obj ⟨B.obj X, v X⟩ :=
      congrArg (fun s : ComposableArrows (OrderedElements (monoidFunctor G)) 0 => s.obj 0)
        (e₁.trans (congrArg ((toAlgebra G).app _) (hval X)))
    obtain rfl : y = (algebraSections h₁ h₂).obj X :=
      congrArg (fun s : ComposableArrows (OrderedElements (monoidFunctor G)) 0 => s.obj 0)
        (e₀.trans (ElementsModule.app_eq_of_comp (a := 𝟙 _) (c := 𝟙 _)
          (congrArg (𝟙 _ ≫ ·) (algebraFamily_algebraVertex h₁ h₂)) _))
    rw [hL] at eq
    replace eq := eq.trans (ihomEdge_nervePairArrow (MarkedFin.keepSteps ()) (MarkedFin.of n) X)
    replace eq := (nerveMap_app_mk₁ (OrderedElements.π _) f).symm.trans eq
    have hf : f.1 = (MarkedFin.keepSteps ()).app (MarkedFin.of n, X) :=
      eq_of_heq (congr_arg_heq (fun s : ComposableArrows FinPtd.{u} 1 => s.hom) eq)
    have hval' := congrFun ((OrderedElements.isCoCartesianEdge_iff _ f).1 hco) j
    rw [hf] at hval'
    refine Eq.trans ?_ hval'
    exact ((prod_sndPart _ j).trans (map_forgetMarked G _ (v X) _)).symm
  have hmap : ∀ {X Y : (DeltaN.{u} 1)ᵒᵖ} (φ : X ⟶ Y)
      (hh : ∀ i, MarkedFin.cut.map φ i = MarkedPos.marked ()),
      a ^ (MarkedFin.cut.obj X).card * v X (Fin.last _) ≤ v Y (Fin.last _) := fun {X Y} φ hh => by
    refine le_trans (le_of_eq ?_) (hv φ (Fin.last _))
    refine Eq.trans ?_ (prod_keepMap_marked (m := n) (MarkedFin.cut.map φ) hh (v X)).symm
    rw [Finset.prod_congr rfl fun i _ => hslot X i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rfl
  let φ : interval 1 ⟶ interval 0 :=
    Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 :
      DeltaN.of.{u} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of fun _ : Fin 1 => ⦋1⦌)
  let σ : interval 0 ⟶ interval 1 :=
    Quiver.Hom.op (fun _ => SimplexCategory.σ (0 : Fin 1) :
      DeltaN.of.{u} (fun _ : Fin 1 => ⦋1⦌) ⟶ DeltaN.of fun _ : Fin 1 => ⦋0⦌)
  have hzero : (MarkedFin.cut.obj (interval.{u} 0)).card = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun c => (c 0).elim0⟩ |> fun h =>
      ((Fintype.card_congr (DeltaN.cellEquiv (interval.{u} 0).unop.shape)).trans
        (Fintype.card_fin _)).symm.trans h
  have hone : (MarkedFin.cut.obj (interval.{u} 1)).card = 1 := DeltaN.numCells_corolla.{u} 1
  have hσ := hmap σ fun i => absurd i.2 (by omega)
  have hφ := hmap φ fun i => by
    change MarkedFin.cutPos φ.unop _ = _
    rw [MarkedFin.cutPos]
    split
    · rename_i d _
      exact (d 0).elim0
    · exact if_pos (Fin.zero_le _)
  rw [hzero, pow_zero, one_mul] at hσ
  rw [hone, pow_one] at hφ
  have hlast : v (interval 0) (Fin.last _) = w (Fin.last n) :=
    (congrFun h0 _).trans (Fin.lastCases_last (motive := fun _ => G))
  rw [← hlast]
  exact (mul_le_mul_right hσ a).trans hφ

/-- The objects over `{1, …, n}` are the families `(c₁, …, cₙ, x)` with `a * x ≤ x`: such a
family is, with its `cᵢ`, the value at `[0]` of a left module, and no other family is. -/
theorem exists_iff (n : ℕ) (w : (OrderedMonoidModule.actionFunctor G).obj (MarkedFin.of.{u} n)) :
    (∃ L : (orderedFamily h₁ h₂) _⦋0⦌, HasFamily h₁ h₂ n L w ∧
      (leftModuleFamily.toAlgebra _ _ _ _).app _ L = nerveEquiv.symm
        ((OrderedElementsModule.toOrdered
          (OrderedMonoidModule.forgetMap G)).obj ⟨MarkedFin.of n, w⟩)) ↔
      a * w (Fin.last n) ≤ w (Fin.last n) := by
  refine ⟨fun ⟨L, hf, _⟩ => mul_le_of_leftModule h₁ h₂ n L w hf, fun hw => ?_⟩
  obtain ⟨L, hb, ha, hf⟩ := exists_leftModules_vertex h₁ h₂ n w hw
  exact ⟨L, ⟨hb, hf _⟩, ha⟩

/-- The value at every interval: the family of a left module `x` with objects `c` at `[k]` is
`(c₁, …, cₙ, a, …, a, x)`, with `k` copies of `a`. -/
theorem exists_family_at (n : ℕ)
    (w : (OrderedMonoidModule.actionFunctor G).obj (MarkedFin.of.{u} n))
    (hw : a * w (Fin.last n) ≤ w (Fin.last n)) :
    ∃ L : (orderedFamily h₁ h₂) _⦋0⦌, ∀ k, familyAt h₁ h₂ L (interval k) = nerveEquiv.symm
      ⟨(MarkedFin.addSteps ()).obj (MarkedFin.of n, interval k), stepsFamily a _ w⟩ := by
  obtain ⟨L, -, -, hf⟩ := exists_leftModules_vertex h₁ h₂ n w hw
  exact ⟨L, fun k => hf _⟩

/-- The ends of the two edges out of the family of a left module at the interval `[k]`. -/
noncomputable abbrev edgeEnds (L : (orderedFamily h₁ h₂) _⦋0⦌) (k : ℕ) :
    (nerve (OrderedElements (monoidFunctor G))) _⦋0⦌ ×
      (nerve (OrderedElements (monoidFunctor G))) _⦋0⦌ :=
  let z := (leftModuleFamily.evaluation (proj G) (OrderedMonoidModule.toBase G) (toAlgebra G)
    (algebraVertex h₁ h₂)).app (op ⦋0⦌) ((nerveEquiv.symm (interval k) : (NDelta.{u} 1) _⦋0⦌), L)
  ((nerve _).δ 0 (ihomEdge z.2.1), (nerve _).δ 0 (ihomEdge z.2.2))

/-- The two edges of a left module with objects `c₁, …, cₙ` at `[k]` end at `k` copies of `a` and
at `(c₁, …, cₙ)`. -/
theorem exists_edgeEnds (n k : ℕ)
    (w : (OrderedMonoidModule.actionFunctor G).obj (MarkedFin.of.{u} n))
    (hw : a * w (Fin.last n) ≤ w (Fin.last n)) :
    ∃ L : (orderedFamily h₁ h₂) _⦋0⦌, edgeEnds h₁ h₂ L k =
      (nerveEquiv.symm ((algebraSections h₁ h₂).obj (interval k)),
        nerveEquiv.symm ((OrderedElementsModule.toOrdered
          (OrderedMonoidModule.forgetMap G)).obj ⟨MarkedFin.of n, w⟩)) := by
  obtain ⟨L, -, ha, -⟩ := exists_leftModules_vertex h₁ h₂ n w hw
  refine ⟨L, Prod.ext ?_ ((objectsEdge_app _).trans ha)⟩
  refine (algebraEdge_app _).2.1.trans ?_
  rw [algebraFamily_algebraVertex]
  exact ComposableArrows.ext₀ rfl

/-- A point sent to the marked one takes the module `x` with the object `c` to `c * x`, with the
algebra acting through `x`: an edge of left modules over that map has these two families at its
ends. -/
theorem exists_edge_act (c x : G) (hx : a * x ≤ x) :
    ∃ e : (orderedFamily h₁ h₂) _⦋1⦌,
      (leftModuleFamily.toBase _ _ _ _).app _ e =
        ComposableArrows.mk₁ (fun _ => MarkedPos.marked () :
          MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0) ∧
      HasFamily h₁ h₂ 1 ((orderedFamily h₁ h₂).δ 1 e) ![c, x] ∧
      HasFamily h₁ h₂ 0 ((orderedFamily h₁ h₂).δ 0 e) fun _ => c * x := by
  let f : (⟨MarkedFin.of 1, ![c, x]⟩ : OrderedElements (OrderedMonoidModule.actionFunctor G)) ⟶
      ⟨MarkedFin.of 0, fun _ => c * x⟩ := ⟨fun _ => MarkedPos.marked (), fun i => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    change ∏ j with MarkedPos.keepMap (fun _ : Fin 1 => (MarkedPos.marked () : MarkedPos Unit 0))
      j = some (0 : Fin 1), (![c, x] : Fin 2 → G) j ≤ c * x
    rw [Finset.filter_true_of_mem fun j _ => ?_, Fin.prod_univ_two]
    · rfl
    · fin_cases j <;> rfl⟩
  let P := inducedFunctor (ULift.down : ULift.{u} (Fin 2) → Fin 2) ⋙ ComposableArrows.mk₁ f
  have hP : ∀ j, a * (P.obj j).val (Fin.last _) ≤ (P.obj j).val (Fin.last _) := by
    rintro ⟨j⟩
    fin_cases j
    · exact hx
    · change a * (c * x) ≤ c * x
      rw [mul_left_comm]
      exact mul_le_mul_right hx c
  obtain ⟨h, hb, -, he⟩ := exists_leftModules h₁ h₂ (P ⋙ OrderedElements.π _)
    (fun j => (P.obj j).val) (fun {_ _} m => (P.map m).2) hP
  let i₀ : InducedCategory (Fin 2) (ULift.down : ULift.{u} (Fin 2) → Fin 2) := ULift.up 0
  let i₁ : InducedCategory (Fin 2) (ULift.down : ULift.{u} (Fin 2) → Fin 2) := ULift.up 1
  let e₀ : (nerve (InducedCategory (Fin 2) (ULift.down : ULift.{u} (Fin 2) → Fin 2))) _⦋1⦌ :=
    ComposableArrows.mk₁ (InducedCategory.homMk (homOfLE zero_le_one) : i₀ ⟶ i₁)
  have hbase : (leftModuleFamily.toBase (proj G) (OrderedMonoidModule.toBase G) (toAlgebra G)
      (algebraVertex h₁ h₂)).app _ (h.app _ e₀) = ComposableArrows.mk₁
        (fun _ => MarkedPos.marked () : MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0) :=
    (app_app_of_comp_eq_edge hb e₀).trans
      ((nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ rfl))
  refine ⟨h.app _ e₀, hbase, ⟨(δ_naturality_apply _ 1 _).trans
    ((congrArg ((NMarked.{u} Unit).δ 1) hbase).trans (ComposableArrows.ext₀ rfl)), ?_⟩,
    (δ_naturality_apply _ 0 _).trans
      ((congrArg ((NMarked.{u} Unit).δ 0) hbase).trans (ComposableArrows.ext₀ rfl)), ?_⟩
  · refine (congrArg (fun L => familyAt h₁ h₂ L (interval 0))
      (δ_naturality_apply h 1 e₀).symm).trans ?_
    exact (app_app_of_comp_eq he (nerveEquiv.symm (interval 0), _)).trans
      (ComposableArrows.ext₀ rfl)
  · refine (congrArg (fun L => familyAt h₁ h₂ L (interval 0))
      (δ_naturality_apply h 0 e₀).symm).trans ?_
    exact (app_app_of_comp_eq he (nerveEquiv.symm (interval 0), _)).trans
      (ComposableArrows.ext₀ rfl)

end Example

/-! ### The extended natural numbers -/

open OrderedMonoidModule

/-- Example: over the algebra `∞` in the extended natural numbers with multiplication, `∞` is a
left module, and so is `0` with any two objects of the numbers. -/
theorem exists_leftModule_enat :
    (∃ L, HasFamily (a := (⊤ : ℕ∞)) le_top le_top 0 L fun _ => (⊤ : ℕ∞)) ∧
      ∃ L, HasFamily (a := (⊤ : ℕ∞)) le_top le_top 2 L ![(3 : ℕ∞), 5, 0] := by
  obtain ⟨L, hf, -⟩ := (exists_iff (a := (⊤ : ℕ∞)) le_top le_top 0 fun _ => ⊤).2 le_top
  obtain ⟨L', hf', -⟩ := (exists_iff (a := (⊤ : ℕ∞)) le_top le_top 2 ![3, 5, 0]).2
    (show (⊤ : ℕ∞) * 0 ≤ 0 by rw [mul_zero])
  exact ⟨⟨L, hf⟩, L', hf'⟩

/-- Non-example: over the algebra `∞`, the number `1` is not a left module. -/
theorem not_exists_leftModule_one :
    ¬ ∃ L, HasFamily (a := (⊤ : ℕ∞)) le_top le_top 0 L fun _ => (1 : ℕ∞) := by
  rintro ⟨L, hf⟩
  have h := mul_le_of_leftModule le_top le_top 0 L (fun _ => (1 : ℕ∞)) hf
  rw [mul_one] at h
  exact absurd (top_le_iff.1 h) ENat.one_ne_top

/-- Left modules over `∞` in the objects with `x ≤ 1`. -/
noncomputable abbrev smallFamily : SSet.{0} :=
  leftModuleFamily (proj ℕ∞) (smallNumbers.ι ≫ OrderedMonoidModule.toBase ℕ∞)
    (smallNumbers.ι ≫ toAlgebra ℕ∞) (algebraVertex (a := (⊤ : ℕ∞)) le_top le_top)

/-- The left module `L` is the number `0`: it lies over the set without points, with the family
`(∞, …, ∞, 0)`. -/
def IsZeroModule (L : smallFamily _⦋0⦌) : Prop :=
  (leftModuleFamily.toBase _ _ _ _).app _ L = NMarked.pt 0 ∧
    ∀ k, ((leftModuleFamily.evaluation _ _ _ _).app (op ⦋0⦌)
      ((nerveEquiv.symm (interval k) : (NDelta.{0} 1) _⦋0⦌), L)).1.1 = nerveEquiv.symm
        ⟨(MarkedFin.addSteps ()).obj (MarkedFin.of 0, interval k), stepsFamily ⊤ _ fun _ => 0⟩

/-- The objects with `x ≤ 1` are no module over the extended natural numbers, as `2 * 1` is not one
of them. -/
theorem not_isCommutativeModule_smallNumbers :
    ¬ IsCommutativeModule (proj ℕ∞) (smallNumbers.ι ≫ OrderedMonoidModule.toBase ℕ∞)
      (smallNumbers.ι ≫ toAlgebra ℕ∞) :=
  OrderedMonoidModule.not_isCommutativeModule_smallNumbers

/-- Example of a weak enrichment that is no module: the objects with `x ≤ 1` have left modules, over
the algebra `∞` the number `0`, with the family `(∞, …, ∞, 0)`. -/
theorem exists_leftModule_smallNumbers : ∃ L, IsZeroModule L := by
  obtain ⟨L, hb, -, hL⟩ := exists_leftModules_vertex (a := (⊤ : ℕ∞)) le_top le_top 0 (fun _ => 0)
    (mul_zero _).le
  have hv : ∀ (X : (DeltaN.{0} 1)ᵒᵖ) (z : (Δ[0] : SSet.{0}) _⦋0⦌),
      ((NDelta.{0} 1 ◁ (SSet.const L : Δ[0] ⟶ _)) ≫
        leftModuleFamily.evaluation _ _ _ _ ≫ fst _ _).app (op ⦋0⦌) (nerveEquiv.symm X, z) =
          nerveEquiv.symm ⟨(MarkedFin.addSteps ()).obj (MarkedFin.of 0, X),
            stepsFamily ⊤ _ fun _ => 0⟩ := fun X z =>
    (congrArg (fun l => ((leftModuleFamily.evaluation _ _ _ _).app (op ⦋0⦌)
      ((nerveEquiv.symm X : (NDelta.{0} 1) _⦋0⦌), l)).1) (const_app_vertex L z)).trans (hL X)
  obtain ⟨h', hb', -, he⟩ := leftModuleFamily.exists_lift_fullSubcomplex _
    (isWeakEnrichment_fullSubcomplex ℕ∞ (Set.Iic 1)) (SSet.const L : Δ[0] ⟶ _) (fun ⟨y, z⟩ => by
      obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective y
      refine (congrArg (fun v => (nerveEquiv v).val (Fin.last _) ∈ Set.Iic 1) (hv X z)).mpr ?_
      exact (Fin.lastCases_last (motive := fun _ => ℕ∞)).trans_le zero_le_one)
  let z : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine ⟨h'.app _ z, ?_, fun k => ?_⟩
  · exact (congrArg (fun φ : Δ[0] ⟶ NMarked.{0} Unit => φ.app _ z) hb').trans
      ((congrArg ((leftModuleFamily.toBase _ _ _ _).app _) (const_app_vertex L z)).trans hb)
  · exact (app_app_of_comp_eq (he =≫ fst _ _) (nerveEquiv.symm (interval k), z)).trans (hv _ z)

/-! ### A monoid acting on a type -/

section Action

open FoundationalLemmas.MonoidAction

attribute [local instance] isDeltaMonoidal_prodTypes

/-- The family of the left module `L` is `(M, …, M, X)` with the maps of the action of `M` on the
type `X`, over no further points and with no objects. -/
def IsActionModule (M X : Type) [Monoid M] [MulAction M X]
    (L : (leftModuleFamily TypeProd.proj (selfModule.toBase TypeProd.proj)
      (selfModule.toAlgebra TypeProd.proj) (monoidVertex M)) _⦋0⦌) : Prop :=
  (leftModuleFamily.toBase _ _ _ _).app _ L = NMarked.pt 0 ∧
    (leftModuleFamily.toAlgebra _ _ _ _).app _ L = nerveEquiv.symm noTypes ∧
    lift (𝟙 (NDelta.{1} 1)) (SSet.const L) ≫ leftModuleFamily.evaluation _ _ _ _ ≫ fst _ _ ≫
      selfModule.arrow _ ≫ arrowEnd _ 0 = nerveMap (actionFam M X)

/-- The map of the family `(M, …, M, X)` at `[0] → [1]`, which picks `0`, is `(m, a) ↦ m • a`. -/
def ActsAtOne (M X : Type) [Monoid M] [MulAction M X] : Prop :=
  ∀ v, underlyingEquiv M X
      (((actionFam M X).map (arrow (SimplexCategory.δ (1 : Fin 2)))).map (markedCell (obj 0)) v) =
    slotEquivFactor Nat.zero_lt_one (v (cell₁ M X 0) (index_act M X 0)) •
      slotEquivElement 1 (v (cell₁ M X 1) (index_act M X 1))

/-- The map of the family `(M, …, M, X)` at `[0] → [2]`, which picks `0`, is
`(m, m', a) ↦ f m m' • a`. -/
def ActsAtTwo (M X : Type) [Monoid M] [MulAction M X] (f : M → M → M) : Prop :=
  ∀ v, underlyingEquiv M X (((actionFam M X).map
      (arrow (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0))).map (markedCell (obj 0)) v) =
    f (slotEquivFactor Nat.zero_lt_two (v (cell₂ M X 0) (index_act_two M X 0)))
        (slotEquivFactor Nat.one_lt_two (v (cell₂ M X 1) (index_act_two M X 1))) •
      slotEquivElement 2 (v (cell₂ M X 2) (index_act_two M X 2))

/-- A monoid `M`, commutative or not, that acts on a type `X` from the left gives a left module
`(M, …, M, X)` in the types with the product.  Its map at `[0] → [1]`, which picks `0`, is
`(m, a) ↦ m • a`, and its map at `[0] → [2]`, which picks `0`, is `(m, m', a) ↦ (m * m') • a`. -/
theorem exists_leftModule_action (M X : Type) [Monoid M] [MulAction M X] :
    ∃ L, IsActionModule M X L ∧ ActsAtOne M X ∧ ActsAtTwo M X fun m m' => m * m' := by
  obtain ⟨L, hb, hr, he⟩ := exists_leftModule M X
  exact ⟨L, ⟨hb, hr, he⟩, actionModule_act M X, actionModule_act_two M X⟩

/-- The order of the factors is kept: for the permutations of three points, acting on the points,
the map of the left module at `[0] → [2]`, which picks `0`, is not `(g, h, a) ↦ (h * g) • a`. -/
theorem exists_leftModule_ne_swapped :
    ∃ L, IsActionModule (Equiv.Perm (Fin 3)) (Fin 3) L ∧
      ¬ ActsAtTwo (Equiv.Perm (Fin 3)) (Fin 3) fun g h => h * g := by
  obtain ⟨L, hb, hr, he⟩ := exists_leftModule (Equiv.Perm (Fin 3)) (Fin 3)
  obtain ⟨v, hv⟩ := exists_act_two_ne_swapped
  exact ⟨L, ⟨hb, hr, he⟩, fun h => hv ((h v).trans (mul_smul _ _ _))⟩

end Action

end LeftModuleFamilySanity

end InfinityCat

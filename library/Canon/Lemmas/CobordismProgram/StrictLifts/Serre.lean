import Canon.Lemmas.CobordismLurie.ExtendedRestriction
import Canon.Lemmas.CobordismProgram.StrictLifts.MapLifts
import Canon.Lemmas.CobordismProgram.StrictLifts.PathLifts
import Canon.Lemmas.InfinityCat.RightAnodyne

/-!
# Lifts through a Serre fibration and bundle maps form weakly equivalent spaces

Let `θ : X → BO(d)` be a Serre fibration.  The smooth families of `d`-manifolds with lifts of their
Gauss maps through `θ` are deformed, by the constant paths, into those with lifts to the space of
paths.  The bundle maps at the starts of the paths form a trivial fibration from these to the
families with bundle maps to `θ*γ_d`.  So the inclusion of the lifts into the bundle maps is a weak
homotopy equivalence.

## Main definitions

* `CobordismProgram.StrictLifts.atStart θ k`: the map to the bundle maps at the starts of paths.

## Main results

* `CobordismProgram.StrictLifts.isWeakEquivalence_ι`: lifts and bundle maps are weakly equivalent.
-/

open Bundle CategoryTheory CobordismProgram.BaseChange CobordismProgram.Topological HigherBord
open HigherCat Set Simplicial TopCat Topology
open scoped unitInterval

noncomputable section

namespace CobordismProgram.StrictLifts

section Boundary

/-- The faces of a simplex, from its restriction to the boundary. -/
theorem yonedaEquiv_boundary_ι {n : ℕ} {Z : SSet.{0}} (t : Δ[n + 1] ⟶ Z) (j : Fin (n + 2)) :
    SSet.yonedaEquiv (SSet.boundary.ι j ≫ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).ι ≫ t) =
      Z.map (SimplexCategory.δ j).op (SSet.yonedaEquiv t) := by
  rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp]
  rfl

variable {k l d : ℕ} {F X : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- The structured families on the faces of a boundary agree over the intersections. -/
theorem mem_of_boundary (f : (∂Δ[l + 1] : SSet.{0}) ⟶ families F E d k)
    {a : Fin (l + 2) → Set (GraphInf F E k l)}
    (ha : ∀ j, (SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)).1 = a j) (i j : Fin (l + 2))
    (z : GraphInf F E k (l + 1)) (hi : z.1.1.2.2.1 i = 0) (hj : z.1.1.2.2.1 j = 0)
    (hz : GraphInf.map (Function.invFun i.succAbove) z ∈ a i) :
    GraphInf.map (Function.invFun j.succAbove) z ∈ a j := by
  let Z := Set (((ℕ → ℝ) × (Fin k → ℝ)) × ((ℕ → ℝ) × (Fin k → ℝ)) × TotalSpace F E)
  let _ : TopologicalSpace Z := ⊤
  let φ : families F E d k ⟶ ContinuousMap.yonedaPresheaf extSimplexTop Z :=
    { app := fun L ↦ TypeCat.ofHom fun G ↦
        ⟨fun s ↦ {w | (((w.1.1, w.1.2, s), w.2.1), w.2.2) ∈ G.1}, continuous_top⟩
      naturality := fun L L' f ↦ rfl }
  have h := CobordismLurie.SpaceModel.faceProj_eq_of_boundary (f ≫ φ) _ (fun _ ↦ rfl) i j
    z.1.1.2.2 hi hj
  rw [← ha] at hz ⊢
  exact (Set.ext_iff.1 h ((z.1.1.1, z.1.1.2.1), z.1.2, z.2)).1 hz

end Boundary

variable {k d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, infiniteGrassmannian d))

/-- The bundle maps at the starts of the paths of a lift to the space of paths. -/
def atStart (k : ℕ) : (lifts (endPlane θ) k : SSet) ⟶
    families (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d k where
  app L := TypeCat.ofHom fun G ↦ ⟨changeValue (startPoint θ) '' G.1.1,
    G.1.2.changeValue (continuous_startPoint θ) (exists_startPoint_eq θ)⟩
  naturality L L' f := by
    ext G : 3
    exact Subtype.ext (map_preimage_changeValue _ _ _).symm

variable {θ}

/-- **The starts of paths form a trivial fibration.** -/
theorem hasLiftingProperty_atStart (hp : HasCubeLifts (pathStart θ)) (k n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι (atStart θ k) := by
  refine ⟨fun {f b} sq ↦ ?_⟩
  let G := SSet.yonedaEquiv b
  obtain ⟨g, hg⟩ := exists_frameMap G.2
  obtain _ | l := n
  · have h₀ : ∀ y, y ∉ overFaces G.1 := by
      rintro y ⟨j, hj⟩
      obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      exact zero_ne_one (hj.symm.trans ((Fin.sum_univ_one _).symm.trans y.1.2.2.2))
    obtain ⟨c, -, hc, hcG⟩ := exists_lift_family hp G.2 hg (g₀ := fun y ↦ (hp.nonempty (g y)).some)
      (fun y hy ↦ (h₀ y hy).elim) fun y hy ↦ (h₀ y hy).elim
    let T : (lifts (endPlane θ) k : SSet) _⦋0⦌ :=
      ⟨⟨liftGraph (endPlane θ) c, hc⟩, fun z hz ↦ hz.2.2⟩
    refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm T, SSet.boundary.hom_ext₀, ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    exact (congrArg _ (SSet.yonedaEquiv.apply_symm_apply T)).trans (Subtype.ext hcG)
  · let a (j : Fin (l + 2)) : (lifts (endPlane θ) k : SSet) _⦋l⦌ :=
      SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)
    have hb : ∀ j, changeValue (startPoint θ) '' (a j).1.1 = GraphInf.map j.succAbove ⁻¹' G.1 :=
      fun j ↦ by
        have h := yonedaEquiv_boundary_ι b j
        rw [← sq.w, ← Category.assoc, SSet.yonedaEquiv_comp] at h
        exact congrArg Subtype.val h
    have hij := mem_of_boundary (f ≫ (lifts (endPlane θ) k).ι) (a := fun j ↦ (a j).1.1) fun j ↦ by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
    obtain ⟨g₀, hg₀, h₀, hq⟩ := exists_faces hp (fun j ↦ (a j).1.2) (fun j ↦ (a j).2) hij hg hb
    obtain ⟨c, hc₀, hc, hcG⟩ := exists_lift_family hp G.2 hg hg₀ h₀
    let T : (lifts (endPlane θ) k : SSet) _⦋l + 1⦌ :=
      ⟨⟨liftGraph (endPlane θ) c, hc⟩, fun z hz ↦ hz.2.2⟩
    refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm T, SSet.boundary.hom_ext fun j ↦ ?_, ?_⟩ <;>
      apply SSet.yonedaEquiv.injective
    · exact (yonedaEquiv_boundary_ι _ j).trans ((congrArg _
        (SSet.yonedaEquiv.apply_symm_apply T)).trans (Subtype.ext (Subtype.ext (hq c hc₀ j))))
    · rw [SSet.yonedaEquiv_comp]
      exact (congrArg _ (SSet.yonedaEquiv.apply_symm_apply T)).trans (Subtype.ext hcG)

variable (θ) in
/-- The points of `X` with the constant paths. -/
def constPath : C(X, PathSpace θ) :=
  ⟨fun x ↦ ⟨(x, .const I (toFrames θ x)), fun _ ↦ rfl, rfl⟩, by fun_prop⟩

/-- The bundle maps at the starts of constant paths are those of the lift. -/
theorem startPoint_constPath {t : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)}
    {t' : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre (endPlane θ))}
    (h : t'.proj = constPath θ t.proj)
    (h' : TangentialFibre.vec t'.snd = TangentialFibre.vec t.snd) : startPoint θ t' = t := by
  obtain ⟨p, u⟩ := t'
  obtain rfl : p = constPath θ t.proj := h
  exact ext_total rfl ((congrArg (fun L : (θ t.proj).1 ≃ₗ[ℝ] (θ t.proj).1 ↦ (L.symm u : ℕ →₀ ℝ))
    (frameEquiv_toFrames θ t.proj)).trans h')

variable (θ) in
/-- The paths become shorter: at time `u` the path starts where it was at time `u`. -/
def shorten : C(I × PathSpace θ, PathSpace θ) :=
  let γ : C((I × PathSpace θ) × I, FrameSpace θ) := ⟨fun y ↦ y.1.2.1.2 (max y.1.1 y.2), by fun_prop⟩
  ⟨fun y ↦ ⟨(y.2.1.1, γ.curry y), fun t ↦ y.2.2.1 _,
    (congrArg y.2.1.2 (max_eq_right y.1.2.2)).trans y.2.2.2⟩, by fun_prop⟩

/-- **Lifts through a Serre fibration and bundle maps form weakly equivalent spaces.** -/
theorem isWeakEquivalence_ι (hθ : θ.IsSerreFibration) (k : ℕ) :
    HigherCat.IsWeakEquivalence (lifts θ k).ι := by
  obtain ⟨s, hs, ⟨H⟩⟩ := InfinityCat.exists_section_of_hasLiftingProperty_boundary (atStart θ k)
    (hasLiftingProperty_atStart (hasCubeLifts_pathStart hθ) k)
  have h₁ : HigherCat.IsWeakEquivalence (atStart θ k) := isWeakEquivalence_of_homotopyInverse _ s
    (HomotopyClass.mk_eq_of_homotopy H) (congrArg HomotopyClass.mk hs)
  let r : C(PathSpace θ, X) := ⟨fun p ↦ p.1.1, by fun_prop⟩
  have h₂ : HigherCat.IsWeakEquivalence
      (liftsMap (q := endPlane θ) (constPath θ) (fun _ ↦ rfl) k) := by
    have h := liftsMapHomotopy (θ := endPlane θ) (q := endPlane θ) (shorten θ) (fun _ _ ↦ rfl) k
    have h₀ : (shorten θ).comp (.prodMk (.const _ 0) (.id _)) = .id _ := ContinuousMap.ext fun p ↦
      Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t ↦ congrArg p.1.2 (max_eq_right t.2.1)))
    have h₁ : (shorten θ).comp (.prodMk (.const _ 1) (.id _)) = (constPath θ).comp r :=
      ContinuousMap.ext fun p ↦ Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t ↦
        (congrArg p.1.2 (max_eq_left t.2.2)).trans p.2.2))
    refine isWeakEquivalence_of_homotopyInverse _ (liftsMap r (fun _ ↦ rfl) k)
      (congrArg _ ((liftsMap_comp _ _ _ _ k).trans (liftsMap_id k))) ?_
    have hr : ∀ {f g : C(PathSpace θ, PathSpace θ)} (_ : f = g) hf hg,
        liftsMap (θ := endPlane θ) (q := endPlane θ) f hf k = liftsMap g hg k := by
      rintro _ _ rfl _ _
      rfl
    exact congrArg _ ((liftsMap_comp _ _ _ _ k).trans (hr h₁ _ _).symm) |>.trans
      ((HomotopyClass.mk_eq_of_homotopy h).symm.trans
        (congrArg _ ((hr h₀ _ _).trans (liftsMap_id k))))
  have e : liftsMap (q := endPlane θ) (constPath θ) (fun _ ↦ rfl) k ≫ atStart θ k =
      (lifts θ k).ι := by
    ext L G : 4
    refine Subtype.ext (Set.ext fun z ↦ ⟨?_, fun hz ↦ ?_⟩)
    · rintro ⟨z', ⟨t, ht, hp, hv⟩, rfl⟩
      have h : changeValue (startPoint θ) z' = (z'.1, t) :=
        Prod.ext rfl (startPoint_constPath hp hv)
      exact h ▸ ht
    · exact ⟨(z.1, ⟨constPath θ z.2.proj, z.2.snd⟩), ⟨z.2, hz, rfl, rfl⟩,
        Prod.ext rfl (startPoint_constPath rfl rfl)⟩
  rw [← e]
  exact h₂.comp h₁

end CobordismProgram.StrictLifts

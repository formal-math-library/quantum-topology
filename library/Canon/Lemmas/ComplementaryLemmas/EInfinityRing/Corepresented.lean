import Canon.AlgebraicGeometry.Spectral.Cospectrum
import Canon.Lemmas.ComplementaryLemmas.EInfinityRing.DerivedMaps

/-!
# Corepresented functors preserve equivalences

## Main results

* `ComplementaryLemmas.EInfinityRing.isPiBijective_spec_map`: the functor `B ↦ Map_{CAlg_R}(A, B)` carries
  equivalences of `E∞`-algebras over `R` to weak homotopy equivalences.
-/

universe u

open CategoryTheory DeltaGeneratedQuillen EInfinityRingSpace
open scoped Topology Topology.Homotopy unitInterval

namespace ComplementaryLemmas.EInfinityRing

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} {A B C : Under R}

/-- Composition with a map of `E∞` ring spaces in the source is continuous. -/
theorem continuous_precomp_hom {X Y Z : EInfinityRingSpace P} (j : Hom X Y) :
    Continuous fun f : Hom Y Z => f.comp j :=
  continuous_induced_rng.2
    ((ContinuousMap.continuous_precomp j.toContinuousMap).comp continuous_induced_dom)

/-- The map of `E∞` ring spaces of a point of `Spec A` depends continuously on the point. -/
theorem continuous_spec_hom : Continuous fun f : (spec A).obj B => f.1.1 :=
  continuous_fst.comp continuous_subtype_val

/-- The path of a point of `Spec A` depends continuously on the point. -/
theorem continuous_spec_path : Continuous fun f : (spec A).obj B => f.1.2 :=
  continuous_snd.comp continuous_subtype_val

/-- Maps of algebras over `R` that lift cubes also lift cubes of points of `Spec A`. -/
theorem hasCubeLifts_spec_map {p : B ⟶ C} (hp : HasCubeLifts (Hom.toContinuousMap p.right)) :
    HasCubeLifts ((spec A).map p).hom := by
  intro n b c h
  let j : Hom (cofibrantReplacement R).ring (cofibrantReplacement A.right).ring :=
    (cofibrantReplacementMap A.hom).hom
  let x : Hom (cofibrantReplacement R).ring B.right := Hom.comp B.hom (cofibrantReplacement R).proj
  obtain ⟨L, hL, hpL⟩ := hasCubeLifts_postcomp (A := A.right) hp n
    ⟨fun s => (b s).1.1, continuous_spec_hom.comp b.continuous⟩
    ⟨fun t => (c t).1.1, continuous_spec_hom.comp c.continuous⟩
    fun s => congrArg (fun f => f.1.1) (h s)
  have hx : Hom.comp p.right x = Hom.comp C.hom (cofibrantReplacement R).proj :=
    congrArg (fun h : R ⟶ C.right => Hom.comp h (cofibrantReplacement R).proj) (Under.w p)
  obtain ⟨G, hG₀, hG₁, hGκ, hG⟩ := (hasCubeLifts_postcomp (A := R) hp).exists_lift_homotopy n
    ⟨fun t => (L t).comp j, (continuous_precomp_hom j).comp L.continuous⟩ (.const _ x)
    ⟨fun q => (b q.2).1.2 q.1, continuous_eval.comp
      (((continuous_spec_path.comp b.continuous).comp continuous_snd).prodMk continuous_fst)⟩
    (fun s => (b s).2.1.trans (congrArg (fun f => f.comp j) (hL s).symm)) (fun s => (b s).2.2)
    ⟨fun q => (c q.2).1.2 q.1, continuous_eval.comp
      (((continuous_spec_path.comp c.continuous).comp continuous_snd).prodMk continuous_fst)⟩
    (fun t => (c t).2.1.trans (congrArg (fun f => f.comp j) (DFunLike.congr_fun hpL t).symm))
    (fun t => (c t).2.2.trans hx.symm) (fun t s => congrArg (fun f => f.1.2 t) (h s))
  refine ⟨⟨fun u => ⟨(L u, (G.comp .prodSwap).curry u), hG₀ u, hG₁ u⟩, ?_⟩, fun s => ?_, ?_⟩
  · exact (L.continuous.prodMk (G.comp .prodSwap).curry.continuous).subtype_mk _
  · exact Subtype.ext (Prod.ext (hL s) (ContinuousMap.ext fun t => hGκ t s))
  · exact ContinuousMap.ext fun u => Subtype.ext (Prod.ext (DFunLike.congr_fun hpL u)
      (ContinuousMap.ext fun t => DFunLike.congr_fun hG (t, u)))

section

variable (w : B ⟶ C)

/-- The pairs of a point of `B` and a path in `C` that ends at its image, as an algebra over `R`. -/
def endPathAlgebra : Under R :=
  Under.mk (Y := (endPathSet w.right).ring) (Hom.comp (constantEndPath w.right) B.hom)

/-- A point with the constant path at its image. -/
def toEndPathAlgebra : B ⟶ endPathAlgebra w := Under.homMk (constantEndPath w.right) rfl

/-- The start of the path. -/
def endPathAlgebraStart : endPathAlgebra w ⟶ C :=
  Under.homMk (endPathStart w.right) (Under.w w)

/-- Shrinking the path is a map of algebras over `R`. -/
def shrinkEndPath (s : I) : endPathAlgebra w ⟶ endPathAlgebra w :=
  Under.homMk (shrinkHom w.right s) rfl

/-- Shrinking the path is continuous on the points of `Spec A`. -/
theorem continuous_spec_map_shrinkEndPath :
    Continuous fun q : (spec A).obj (endPathAlgebra w) × I =>
      ((spec A).map (shrinkEndPath w q.2)).hom q.1 := by
  have h₁ := (continuous_shrinkHom_comp w.right (cofibrantReplacement A.right).ring).comp
    (f := fun q : (spec A).obj (endPathAlgebra w) × I => (q.1.1.1, q.2))
    ((continuous_spec_hom.comp continuous_fst).prodMk continuous_snd)
  have h₂ := (continuous_shrinkHom_comp w.right (cofibrantReplacement R).ring).comp
    (f := fun q : ((spec A).obj (endPathAlgebra w) × I) × I => (q.1.1.1.2 q.2, q.1.2))
    ((continuous_eval.comp ((continuous_spec_path.comp (continuous_fst.comp continuous_fst)).prodMk
      continuous_snd)).prodMk (continuous_snd.comp continuous_fst))
  exact (h₁.prodMk (ContinuousMap.curry ⟨_, h₂⟩).continuous).subtype_mk _

variable (A) in
/-- The points with constant paths are a deformation retract, also on the points of `Spec A`. -/
theorem isPiBijective_spec_map_toEndPathAlgebra :
    IsPiBijective ((spec A).map (toEndPathAlgebra w)).hom :=
  bijective_of_deformation _
    ((spec A).map (Under.homMk (endPathSet w.right).fst rfl : endPathAlgebra w ⟶ B)).hom
    (fun _ => rfl) ⟨_, continuous_spec_map_shrinkEndPath w⟩
    (fun f => congrArg (fun h => ((spec A).map h).hom f)
      (Under.UnderMorphism.ext (shrinkHom_zero w.right) : shrinkEndPath w 0 = 𝟙 _))
    (fun f => congrArg (fun h => ((spec A).map h).hom f)
      (Under.UnderMorphism.ext (shrinkHom_one w.right) : shrinkEndPath w 1 =
        (Under.homMk (endPathSet w.right).fst rfl : endPathAlgebra w ⟶ B) ≫ toEndPathAlgebra w))
    fun _ _ => rfl

end

/-- The functor `B ↦ Map_{CAlg_R}(A, B)` carries equivalences to weak homotopy equivalences. -/
theorem isPiBijective_spec_map {w : B ⟶ C} (hw : IsPiBijective (Hom.toContinuousMap w.right)) :
    IsPiBijective ((spec A).map w).hom :=
  isPiBijective_comp (isPiBijective_spec_map_toEndPathAlgebra A w)
    (isPiBijective_of_hasCubeLifts (hasCubeLifts_spec_map (A := A) (p := endPathAlgebraStart w)
      (hasCubeLifts_endPathStart w.right hw)))

/-- The identity of an algebra `A` over `R`, as a point of `Spec A` over `A`: the map `Q A → A` from the
cofibrant replacement, with the constant path. -/
noncomputable def specIdentity (A : Under R) : (spec A).obj A :=
  ⟨((cofibrantReplacement A.right).proj,
    .const I (Hom.comp A.hom (cofibrantReplacement R).proj)),
    hom_ext fun x => ((cofibrantReplacementMap A.hom).proj_hom x).symm, rfl⟩

/-- The point of `Spec R` over an algebra `B` over `R`, the structure map with the constant path. -/
noncomputable def specBasePoint (B : Under R) : (spec (Under.mk (𝟙 R))).obj B :=
  ⟨(Hom.comp B.hom (cofibrantReplacement R).proj,
    .const I (Hom.comp B.hom (cofibrantReplacement R).proj)),
    congrArg (Hom.comp B.hom (cofibrantReplacement R).proj).comp
      (cofibrantReplacementMap_id R).symm,
    rfl⟩

/-- The points of `Spec R` over an algebra `B` over `R` are contracted to the structure map. -/
theorem exists_contraction_spec (B : Under R) :
    ∃ H : C((spec (Under.mk (𝟙 R))).obj B × I, (spec (Under.mk (𝟙 R))).obj B),
      (∀ f, H (f, 0) = f) ∧ (∀ f, H (f, 1) = specBasePoint B) ∧
        ∀ s, H (specBasePoint B, s) = specBasePoint B := by
  have hid (f : Hom (cofibrantReplacement R).ring B.right) :
      f.comp (cofibrantReplacementMap (𝟙 R : R ⟶ R)).hom = f :=
    congrArg f.comp (cofibrantReplacementMap_id R)
  let γ : C(((spec (Under.mk (𝟙 R))).obj B × I) × I, Hom (cofibrantReplacement R).ring B.right) :=
    ⟨fun q => q.1.1.1.2 (max q.1.2 q.2), continuous_eval.comp
      ((continuous_spec_path.comp (continuous_fst.comp continuous_fst)).prodMk (by fun_prop))⟩
  refine ⟨⟨fun q => ⟨(q.1.1.2 q.2, γ.curry q), ?_, ?_⟩, ?_⟩, fun f => ?_, fun f => ?_, fun s => ?_⟩
  · exact (congrArg q.1.1.2 (max_eq_left unitInterval.nonneg')).trans (hid _).symm
  · exact (congrArg q.1.1.2 (max_eq_right unitInterval.le_one')).trans q.1.2.2
  · exact Continuous.subtype_mk ((continuous_eval.comp
      ((continuous_spec_path.comp continuous_fst).prodMk continuous_snd)).prodMk
        γ.curry.continuous) _
  · exact Subtype.ext (Prod.ext (f.2.1.trans (hid f.1.1))
      (ContinuousMap.ext fun t => congrArg f.1.2 (max_eq_right unitInterval.nonneg')))
  · exact Subtype.ext (Prod.ext f.2.2
      (ContinuousMap.ext fun t => (congrArg f.1.2 (max_eq_left unitInterval.le_one')).trans f.2.2))
  · exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => rfl))

/-- The map of a filled ring to its base induces the identity of `π₀ A`. -/
theorem FilledRing.pi0Comp_proj {A : EInfinityRingSpace P} (E : FilledRing A) (R : A.Pi0Ring) :
    E.proj.pi0Comp (E.pi0Ring R) = R.equiv :=
  funext fun x => E.pi0Equiv.apply_symm_apply (R.equiv x)

/-- A map `A → B`, read as a map from a filled ring over `A`, on `π₀ A`. -/
theorem FilledRing.pi0Comp_comp_proj {A B : EInfinityRingSpace P} (E : FilledRing A) (f : Hom A B)
    (R : A.Pi0Ring) : (f.comp E.proj).pi0Comp (E.pi0Ring R) = f.pi0Comp R :=
  funext fun x => (congrFun (Hom.pi0Comp_comp f E.proj _) x).trans
    (congrArg f.toContinuousMap.onPathComponents (congrFun (E.pi0Comp_proj R) x))

end ComplementaryLemmas.EInfinityRing

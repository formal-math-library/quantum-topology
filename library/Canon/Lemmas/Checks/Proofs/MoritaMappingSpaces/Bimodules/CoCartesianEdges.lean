import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.Bimodules.Families
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.Basic
import Canon.Lemmas.InfinityCat.FamilyTensor.Evaluation
import Canon.Lemmas.InfinityCat.RelativeFamilies

/-!
# CoCartesian edges of the bimodules between two algebras

The bimodules between two algebras form an inner fibration over the nerve of the opposite of `Δᵐ`.
A map of bimodules is coCartesian if its value at every object over the interval is coCartesian.
Over an inert morphism the converse holds.

## Main results

* `Checks.MoritaMapping.innerFibration_proj`
* `Checks.MoritaMapping.isCoCartesianEdge_proj_of_values`
* `Checks.MoritaMapping.exists_edge_of_isInertEdge`
* `Checks.MoritaMapping.isCoCartesianEdge_proj_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat InfinityCat

noncomputable section

namespace Checks.MoritaMapping

variable {m : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)} {A B : NDelta.{u} (m + 1) ⟶ C}
  {T : SSet.{u}}

/-- The value of an edge of bimodules at an object over the interval. -/
def edgeValue (e : (deltaBimodules p A B : SSet.{u}) _⦋1⦌) (ζ : interval.{u} _⦋0⦌) : C _⦋1⦌ :=
  ((ihom.ev interval.{u}).app C).app _ (interval.{u}.σ 0 ζ, e.1.1)

/-- The values of the edges in a family of bimodules. -/
theorem edgeValue_app (g : T ⟶ (deltaBimodules p A B : SSet.{u})) (t : T _⦋1⦌)
    (ζ : interval.{u} _⦋0⦌) :
    edgeValue (g.app _ t) ζ = (family g).app _ (interval.{u}.σ 0 ζ, t) := by
  rw [family, MonoidalClosed.uncurry_eq]
  rfl

/-- The part that is prescribed when a family of bimodules is extended is a union of products. -/
theorem familyBoundary_eq_unionProd (R : T.Subcomplex) :
    familyBoundary R = (⨆ v : Fin 2, Subcomplex.range (NDelta.endpoint.{u} v)).unionProd R := by
  ext d x
  refine Iff.trans ?_ (Subcomplex.mem_unionProd_iff _ _ x).symm
  simp only [familyBoundary, Subfunctor.max_obj, Subfunctor.iSup_obj, Set.mem_union,
    Set.mem_iUnion]
  refine or_congr Iff.rfl (exists_congr fun v => ⟨?_, ?_⟩)
  · rintro ⟨y, rfl⟩
    exact ⟨y.1, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨(y, x.2), Prod.ext hy rfl⟩

/-- The bimodules between two algebras form an inner fibration. -/
theorem innerFibration_proj [InnerFibration p] (hA : A ≫ p = 𝟙 _) (hB : B ≫ p = 𝟙 _) :
    InnerFibration (deltaBimodules.proj p A B) := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {g τ} sq => ?_⟩
  obtain ⟨G, hG, -, -, hext⟩ := exists_extension_of_family hA hB Λ[_, i] g τ sq.w
  have : innerAnodyneExtensions (familyBoundary.{u} Λ[_, i]).ι := by
    rw [familyBoundary_eq_unionProd]
    exact innerAnodyneExtensions_unionProd_ι _ _ (innerAnodyneExtensions.horn_ι h0 hn)
  have := this p (mem_innerFibrations p)
  have sq' : CommSq G (familyBoundary Λ[_, i]).ι p (interval.{u} ◁ τ ≫ intervalBase.{u} m) := ⟨hG⟩
  obtain ⟨f, -, hf, hfτ⟩ := hext sq'.lift sq'.fac_left sq'.fac_right fun _ t ht => absurd (by
    rw [SSet.horn_obj_zero]
    trivial) ht
  exact ⟨⟨⟨f, hf, hfτ⟩⟩⟩

/-- An edge of bimodules all of whose values are coCartesian is coCartesian. -/
theorem isCoCartesianEdge_proj_of_values (hp : IsCoCartesianFibration p) (hA : A ≫ p = 𝟙 _)
    (hB : B ≫ p = 𝟙 _) (e : (deltaBimodules p A B : SSet.{u}) _⦋1⦌)
    (he : ∀ ζ, IsCoCartesianEdge p (edgeValue e ζ)) :
    IsCoCartesianEdge (deltaBimodules.proj p A B) e := by
  intro n σ₀ τ h h₁
  obtain ⟨G, hG, hGσ, -, hext⟩ := exists_extension_of_family hA hB Λ[n + 2, 0] σ₀ τ h
  have hU := familyBoundary_eq_unionProd.{u} (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex)
  obtain ⟨F, hF, hFp⟩ := hp.exists_relative_family_horn_filler _ (Subcomplex.homOfLE hU.ge ≫ G)
    (interval.{u} ◁ τ ≫ intervalBase.{u} m) (by rw [Category.assoc, hG]; rfl) fun ζ => by
      have hζ := he ζ
      rw [← h₁, edgeValue_app] at hζ
      exact (congrArg (IsCoCartesianEdge p) (hGσ _ (interval.{u}.σ 0 ζ, (hornInitialEdge n).1)
        (hornInitialEdge n).2)).mpr hζ
  obtain ⟨f, -, hf, hfτ⟩ := hext F (by
    ext d x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hF d) ⟨x.1, hU.le d x.2⟩) hFp
    fun _ t ht => absurd (by
      rw [SSet.horn_obj_zero]
      trivial) ht
  exact ⟨f, hf, hfτ⟩

/-- The two algebras send a pair of inert edges to a coCartesian edge. -/
theorem isCoCartesianEdge_ends (hA : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p A)
    (hB : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p B) (v : Fin 2) {e : (NDelta.{u} 1) _⦋1⦌}
    {f : (NDelta.{u} m) _⦋1⦌} (he : NDelta.IsInertEdge e) (hf : NDelta.IsInertEdge f) :
    IsCoCartesianEdge p ((![A, B] v).app _ ((inv (NDelta.split.{u} m)).app _ (e, f))) := by
  have hAB : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p (![A, B] v) := by
    fin_cases v
    exacts [hA, hB]
  refine hAB.2 _ (isCoCartesianEdge_id _) ?_
  have hs : (NDelta.split.{u} m).app _ ((inv (NDelta.split.{u} m)).app _ (e, f)) = (e, f) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id (NDelta.split.{u} m)) _) _
  exact (isInertEdge_split m _).2 ((congrArg (fun s : (NDelta.{u} 1 ⊗ NDelta.{u} m) _⦋1⦌ =>
    NDelta.IsInertEdge s.1 ∧ NDelta.IsInertEdge s.2) hs).mpr ⟨he, hf⟩)

/-- Over an inert morphism every bimodule has a map to another one with coCartesian values. -/
theorem exists_edge_of_isInertEdge (hp : IsCoCartesianFibration p)
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p A) (hB : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p B)
    (x : (deltaBimodules p A B : SSet.{u}) _⦋0⦌) {f : (NDelta.{u} m) _⦋1⦌}
    (hf : NDelta.IsInertEdge f) (hx : (NDelta.{u} m).δ 1 f = (deltaBimodules.proj p A B).app _ x) :
    ∃ e : (deltaBimodules p A B : SSet.{u}) _⦋1⦌, (deltaBimodules p A B : SSet.{u}).δ 1 e = x ∧
      (deltaBimodules.proj p A B).app _ e = f ∧ ∀ ζ, IsCoCartesianEdge p (edgeValue e ζ) := by
  let z : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let R : (Δ[1] : SSet.{u}).Subcomplex := Subcomplex.ofSimplex z
  let τ : Δ[1] ⟶ NDelta.{u} m := yonedaEquiv.symm f
  have hτ : τ.app _ (yonedaEquiv (𝟙 Δ[1])) = f := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have hz : z ∈ R.obj (op ⦋0⦌) := (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨𝟙 _, by simp⟩
  have hR : R.ι = SSet.const z := by
    ext d y
    obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff z y.1).1 y.2
    exact hφ.symm.trans (congrArg (fun φ : d.unop ⟶ ⦋0⦌ => (Δ[1] : SSet.{u}).map φ.op z)
      (Subsingleton.elim _ _))
  obtain ⟨G, hG, hGR, hGv, hext⟩ := exists_extension_of_family hA.1 hB.1 R (SSet.const x) τ (by
    rw [hR, const_comp, const_comp, ← hx, ← hτ, ← δ_naturality_apply, stdSimplex_δ_one_id])
  have hU := familyBoundary_eq_unionProd.{u} R
  let M : Set (interval.{u} _⦋1⦌) := {e | NDelta.IsInertEdge ((NDelta.overProj.{u} _).app _ e)}
  have hM : ∀ ζ, interval.{u}.σ 0 ζ ∈ M := fun ζ => by
    change NDelta.IsInertEdge _
    rw [σ_naturality_apply]
    exact isInertEdge_degenerate _ _
  have hinert : ∀ w : (Δ[1] : SSet.{u}) _⦋1⦌, NDelta.IsInertEdge (τ.app _ w) := fun w => by
    obtain ⟨t, rfl⟩ | rfl := interval_edge_cases w
    · rw [σ_naturality_apply]
      exact isInertEdge_degenerate _ _
    · exact hτ.symm ▸ hf
  obtain ⟨F, hF, hFp, hFM⟩ := exists_transport_from_vertex_zero hp 1 _ M
    (interval.{u} ◁ τ ≫ intervalBase.{u} m) (Subcomplex.homOfLE hU.ge ≫ G)
    (by rw [Category.assoc, hG]; rfl) (by
      rintro ⟨⟨e, w⟩, hew⟩ hm
      have he : e ∈ M := by
        rcases hm with h | ⟨-, ζ, rfl⟩
        exacts [h.1, hM ζ]
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hew with hw | hE
      · obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff z w).1 hw
        have hw' : (⟨w, hw⟩ : (R : SSet.{u}) _⦋1⦌) = (R : SSet.{u}).σ 0 ⟨z, hz⟩ :=
          Subtype.ext (hφ.symm.trans (congrArg
            (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (Δ[1] : SSet.{u}).map φ.op z) (Subsingleton.elim _ _)))
        exact (congrArg (IsCoCartesianEdge p) ((hGR _ (e, w) hw).trans
          (congrArg (fun w => (family (SSet.const x)).app _ (e, w)) hw'))).mpr
            (isCoCartesianEdge_family (SSet.const x) he _)
      · simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hE
        obtain ⟨v, y, rfl⟩ := hE
        exact (congrArg (IsCoCartesianEdge p) (hGv v _ (y, w) (hU.ge _ hew))).mpr
          (isCoCartesianEdge_ends hA hB v he (hinert w)))
  obtain ⟨f', hf', hfR, hfτ⟩ := hext F (by
    ext d x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hF d) ⟨x.1, hU.le d x.2⟩) hFp
    fun e t _ he => hFM _ (Or.inl ⟨he, t, rfl⟩)
  refine ⟨f'.app _ (yonedaEquiv (𝟙 Δ[1])), ?_, ?_, fun ζ => ?_⟩
  · rw [← δ_naturality_apply, stdSimplex_δ_one_id]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hfR _) ⟨z, hz⟩).trans
      (SSet.const_app_vertex x _)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hfτ _) _).trans hτ
  · rw [edgeValue_app, hf']
    exact hFM _ (Or.inr ⟨trivial, ζ, rfl⟩)

/-- An edge of bimodules over an inert morphism is coCartesian exactly when all its values are. -/
theorem isCoCartesianEdge_proj_iff (hp : IsCoCartesianFibration p)
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p A) (hB : IsDeltaAlg (𝟙 (NDelta.{u} (m + 1))) p B)
    (e : (deltaBimodules p A B : SSet.{u}) _⦋1⦌)
    (hi : NDelta.IsInertEdge ((deltaBimodules.proj p A B).app _ e)) :
    IsCoCartesianEdge (deltaBimodules.proj p A B) e ↔
      ∀ ζ, IsCoCartesianEdge p (edgeValue e ζ) := by
  refine ⟨fun he ζ => ?_, isCoCartesianEdge_proj_of_values hp hA.1 hB.1 e⟩
  have := hp.1
  have hq := innerFibration_proj hA.1 hB.1
  obtain ⟨e', h₁, hpe, hv⟩ := exists_edge_of_isInertEdge hp hA hB _ hi
    (δ_naturality_apply (deltaBimodules.proj p A B) 1 e).symm
  have he' := isCoCartesianEdge_proj_of_values hp hA.1 hB.1 e' hv
  -- the edge is the one with coCartesian values followed by an invertible edge
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := he'.exists_two_simplex e h₁.symm
    ((NDelta.{u} m).σ 1 ((deltaBimodules.proj p A B).app _ e))
    ((δ_comp_σ_succ_apply (1 : Fin 2) _).trans hpe.symm) (δ_comp_σ_self_apply (1 : Fin 2) _)
  have hσ₀ := IsCoCartesianEdge.second_of_triangle hq σ (hσ₂ ▸ he') (hσ₁ ▸ he)
  obtain ⟨I⟩ := hσ₀.invStruct_of_degenerate (by
    rw [δ_naturality_apply, hσ]
    exact δ_comp_σ_of_le_apply (i := 0) (j := (0 : Fin 1)) le_rfl _)
  let w : (deltaBimodules p A B : SSet.{u}) ⟶ C := lift (SSet.const ζ) (𝟙 _) ≫ family (𝟙 _)
  have hw : ∀ e : (deltaBimodules p A B : SSet.{u}) _⦋1⦌, w.app _ e = edgeValue e ζ := fun e =>
    (congrArg (fun ε => (family (𝟙 (deltaBimodules p A B : SSet.{u}))).app _ (ε, e))
      (InfinityCat.const_app_one ζ e)).trans (edgeValue_app (𝟙 _) e ζ).symm
  have h := IsCoCartesianEdge.long_of_triangle hp.1 (w.app _ σ)
    (by rw [← δ_naturality_apply, hσ₂, hw]; exact hv ζ)
    (by
      rw [← δ_naturality_apply]
      exact isCoCartesianEdge_of_isInvertibleEdge hp.1 ((Edge.mk' _).map w) ⟨(I.map w).ofEq rfl⟩)
  rwa [← δ_naturality_apply, hσ₁, hw] at h

end Checks.MoritaMapping

end

import Canon.AlgebraicGeometry.Variety.RationallyConnected
import Canon.Lemmas.ComplementaryLemmas.RationallyConnected.Diagonal

/-!
# Schemes without rational curves are not rationally chain connected

Let `k` be algebraically closed and let every map from an open part of the affine line to `X` be
constant. A rational map to `X` from a connected union of rational curves, defined on a connected
part of it, is then constant. So the pairs of points of `X` that a family of such unions joins lie
on the diagonal.

## Main results

* `ComplementaryLemmas.RationallyConnected.subsingleton_of_isRationallyChainConnected`: such an `X` is not
  rationally chain connected, unless it is a point.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace ComplementaryLemmas.RationallyConnected

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- If every map to `X` from an open subset of the affine line is constant, so is every map from a
scheme that is embedded in the affine line as an open part. -/
theorem subsingleton_range_of_isOpenImmersion {f : X ⟶ Spec (.of k)}
    (hf : ∀ (O : 𝔸(ULift.{u} (Fin 1); Spec (.of k)).Opens) (c : O.toScheme ⟶ X),
      c ≫ f = O.ι ≫ 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k) → (Set.range c).Subsingleton)
    {T : Scheme.{u}} (i : T ⟶ 𝔸(ULift.{u} (Fin 1); Spec (.of k))) [IsOpenImmersion i] (c : T ⟶ X)
    (hc : c ≫ f = i ≫ 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)) :
    (Set.range c).Subsingleton := by
  have h := hf i.opensRange (i.isoOpensRange.inv ≫ c) (by
    rw [Category.assoc, hc, Scheme.Hom.isoOpensRange_inv_comp_assoc])
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  have hx (x : T) : (i.isoOpensRange.inv ≫ c) (i.isoOpensRange.hom x) = c x := by
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc]
  rw [← hx x, ← hx y]
  exact h ⟨_, rfl⟩ ⟨_, rfl⟩

/-- A representative of a rational curve is a map over the field. -/
theorem hom_comp_eq {f : X ⟶ Spec (.of k)} (φ : RationalCurve f)
    {χ : 𝔸(ULift.{u} (Fin 1); Spec (.of k)).PartialMap X} (h : χ.toRationalMap = φ.1) :
    χ.hom ≫ f = χ.domain.ι ≫ 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k) := by
  let : X.Over (Spec (.of k)) := ⟨f⟩
  have : IsReduced (Spec (.of k)) := inferInstance
  have h₁ : χ.toRationalMap.IsOver (Spec (.of k)) := h ▸ φ.2
  exact (Scheme.PartialMap.isOver_iff.mp
    (Scheme.PartialMap.isOver_toRationalMap_iff_of_isSeparated.mp h₁))

variable [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- If `X` has no rational curves, a map to `X` from an open part `V` of `F` sends the points of `V`
on rational curves of `F` to closed points. -/
theorem isClosed_apply_of_isJoined {f : X ⟶ Spec (.of k)} [LocallyOfFiniteType f]
    (hf : ∀ (O : 𝔸(ULift.{u} (Fin 1); Spec (.of k)).Opens) (c : O.toScheme ⟶ X),
      c ≫ f = O.ι ≫ 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k) → (Set.range c).Subsingleton)
    {κ : Type u} [Field κ] (e : Spec (.of κ) ⟶ Spec (.of k)) [IsIso e]
    {F : Scheme.{u}} {t : F ⟶ Spec (.of κ)} {V : F.Opens} {v : V.toScheme ⟶ X}
    (hv : v ≫ f = V.ι ≫ t ≫ e) (c : V) (hc : IsJoinedByRationalCurve t c c) : IsClosed {v c} := by
  obtain ⟨φ, χ, hχ, hc, -⟩ := hc
  have hχ' := hom_comp_eq φ hχ
  let i : (χ.hom ⁻¹ᵁ V).toScheme ⟶ 𝔸(ULift.{u} (Fin 1); Spec (.of k)) :=
    (χ.hom ⁻¹ᵁ V).ι ≫ χ.domain.ι ≫ AffineSpace.map _ e
  have hi : IsOpenImmersion i := by
    have := (AffineSpace.isPullback_map (n := ULift.{u} (Fin 1)) e).isIso_fst_of_isIso
    exact inferInstanceAs (IsOpenImmersion (_ ≫ χ.domain.ι ≫ AffineSpace.map _ _))
  have hi' : ((χ.hom ∣_ V) ≫ v) ≫ f = i ≫ 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k) := by
    simp only [Category.assoc, hv, i, AffineSpace.map_over]
    rw [morphismRestrict_ι_assoc, reassoc_of% hχ']
  have hconst := subsingleton_range_of_isOpenImmersion hf i ((χ.hom ∣_ V) ≫ v) hi'
  have : LocallyOfFiniteType (((χ.hom ∣_ V) ≫ v) ≫ f) := by
    rw [hi']
    infer_instance
  have : LocallyOfFiniteType ((χ.hom ∣_ V) ≫ v) := locallyOfFiniteType_of_comp _ f
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have : JacobsonSpace (χ.hom ⁻¹ᵁ V).toScheme :=
    LocallyOfFiniteType.jacobsonSpace ((χ.hom ∣_ V) ≫ v)
  obtain ⟨_, hoV, o, rfl⟩ := mem_closure_iff.mp hc V V.isOpen c.2
  obtain ⟨w, -, hw⟩ := nonempty_inter_closedPoints (Z := (Set.univ : Set (χ.hom ⁻¹ᵁ V).toScheme))
    ⟨⟨o, hoV⟩, trivial⟩ isOpen_univ.isLocallyClosed
  have hx : IsClosed {((χ.hom ∣_ V) ≫ v) w} :=
    ((χ.hom ∣_ V) ≫ v).closePoints_subset_preimage_closedPoints hw
  suffices v c = ((χ.hom ∣_ V) ≫ v) w from this ▸ hx
  by_contra hne
  have hN : IsOpen (V.ι '' (v ⁻¹' {((χ.hom ∣_ V) ≫ v) w}ᶜ)) :=
    V.ι.isOpenEmbedding.isOpenMap _ (hx.isOpen_compl.preimage v.continuous)
  obtain ⟨_, ⟨y, hy, hy'⟩, o', rfl⟩ := mem_closure_iff.mp hc _ hN ⟨c, hne, rfl⟩
  have ho' : o' ∈ χ.hom ⁻¹ᵁ V := show χ.hom o' ∈ V from hy' ▸ y.2
  refine hy ?_
  have : (χ.hom ∣_ V) ⟨o', ho'⟩ = y :=
    Subtype.ext ((morphismRestrict_base_coe χ.hom V ⟨o', ho'⟩).trans hy'.symm)
  rw [← this]
  exact hconst ⟨_, rfl⟩ ⟨_, rfl⟩

/-- Over an algebraically closed field, a separated scheme without rational curves that is
rationally chain connected is a point. -/
theorem subsingleton_of_isRationallyChainConnected {f : X ⟶ Spec (.of k)} [LocallyOfFiniteType f]
    [IsSeparated f]
    (hf : ∀ (O : 𝔸(ULift.{u} (Fin 1); Spec (.of k)).Opens) (c : O.toScheme ⟶ X),
      c ≫ f = O.ι ≫ 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k) → (Set.range c).Subsingleton)
    (h : IsRationallyChainConnected f) : Subsingleton X := by
  obtain ⟨hX, B, C, g, π, hg, hg', hπ, hC, ψ, hψ, hconn, hdom⟩ := h
  have : LocallyOfFiniteType g := hg.toLocallyOfFiniteType
  have : QuasiCompact g := hg.toQuasiCompact
  have : NoetherianSpace C := by
    have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (π ≫ g)
    have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (π ≫ g)
    have : IsNoetherian C := {}
    infer_instance
  have hfac (b : B) : π.fiberι b ≫ π = π.fiberToSpecResidueField b ≫ B.fromSpecResidueField b :=
    π.fiber_fac b
  have key (b : B) (hb : IsClosed {b}) (u u' : ψ.domain) (hu : (ψ.domain.ι ≫ π) u = b)
      (hu' : (ψ.domain.ι ≫ π) u' = b) : ψ.hom u = ψ.hom u' := by
    have := hconn b hb
    have : NoetherianSpace ((ψ.domain.ι ≫ π).fiber b) :=
      (ψ.domain.ι.isOpenEmbedding.isInducing.comp
        ((ψ.domain.ι ≫ π).fiberι b).isEmbedding.isInducing).noetherianSpace
    have : IsIso (B.fromSpecResidueField b ≫ g) := by
      rw [← SpecMap_residueFieldIsoBase_inv g b hb]
      infer_instance
    have hcl (u : ψ.domain) (hu : (ψ.domain.ι ≫ π) u = b) : IsClosed {ψ.hom u} := by
      have hc : π.fiberι b ((π.fiberHomeo b).symm ⟨ψ.domain.ι u, hu⟩) = u.1 :=
        π.fiberι_fiberHomeo_symm b ⟨ψ.domain.ι u, hu⟩
      have := isClosed_apply_of_isJoined hf (κ := B.residueField b) (B.fromSpecResidueField b ≫ g)
        (F := π.fiber b) (t := π.fiberToSpecResidueField b) (V := π.fiberι b ⁻¹ᵁ ψ.domain)
        (v := (π.fiberι b ∣_ ψ.domain) ≫ ψ.hom) (by
          rw [Category.assoc, hψ, Category.assoc, morphismRestrict_ι_assoc, reassoc_of% hfac b])
        ⟨(π.fiberHomeo b).symm ⟨ψ.domain.ι u, hu⟩, show π.fiberι b _ ∈ ψ.domain from hc ▸ u.2⟩
        ((hC b hb).2 _)
      have hu : (π.fiberι b ∣_ ψ.domain) ⟨(π.fiberHomeo b).symm ⟨ψ.domain.ι u, hu⟩,
          show π.fiberι b _ ∈ ψ.domain from hc ▸ u.2⟩ = u :=
        Subtype.ext ((morphismRestrict_base_coe (π.fiberι b) ψ.domain _).trans hc)
      rwa [← hu]
    have := eq_of_forall_isClosed ((ψ.domain.ι ≫ π).fiberι b ≫ ψ.hom).continuous
      (fun s ↦ hcl _ (((ψ.domain.ι ≫ π).fiberHomeo b) s).2)
      (((ψ.domain.ι ≫ π).fiberHomeo b).symm ⟨u, hu⟩)
      (((ψ.domain.ι ≫ π).fiberHomeo b).symm ⟨u', hu'⟩)
    rwa [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.fiberι_fiberHomeo_symm,
      Scheme.Hom.fiberι_fiberHomeo_symm] at this
  refine subsingleton_of_isDominant (f := f) _ hdom ?_ fun w hw ↦ ?_
  · rw [pullback.lift_fst_assoc, Category.assoc, hψ]
    infer_instance
  have : JacobsonSpace B := LocallyOfFiniteType.jacobsonSpace g
  have := (pullback.fst (ψ.domain.ι ≫ π) (ψ.domain.ι ≫ π) ≫
    (ψ.domain.ι ≫ π)).closePoints_subset_preimage_closedPoints hw
  have h : (pullback.snd (ψ.domain.ι ≫ π) (ψ.domain.ι ≫ π) ≫ ψ.domain.ι ≫ π) w =
      (pullback.fst (ψ.domain.ι ≫ π) (ψ.domain.ι ≫ π) ≫ ψ.domain.ι ≫ π) w := by
    rw [pullback.condition]
  simp only [← Scheme.Hom.comp_apply, pullback.lift_fst, pullback.lift_snd]
  exact key _ this _ _ rfl h

end ComplementaryLemmas.RationallyConnected

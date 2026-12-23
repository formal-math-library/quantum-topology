import Canon.Bordism.Higher.Stable
import Canon.Lemmas.HigherCat.HomotopyColimitFiltered
import Canon.Lemmas.Tangle.Higher.Colimit.Family

/-!
# The space of bordisms as a homotopy colimit over finite-dimensional subspaces

The bordisms embedded in `V × ℝ^d`, for a finite-dimensional subspace `V` of `ℝ^∞`, form a part of
the space of all bordisms, and a basis of `V` identifies this part with the space of bordisms
embedded in `ℝ^r × ℝ^d`.  The space of all bordisms is the colimit and the homotopy colimit of
these parts.

## Main definitions

* `HigherBord.PBord.within n d V`: the bordisms embedded in `V × ℝ^d`.
* `HigherBord.PBord.toWithin e`: the map from `HigherBord.PBordV r n d` given by a basis of `V`.
* `HigherBord.PBord.withinCocone n d`: the diagram of these parts and their inclusions.

## Main results

* `HigherBord.PBord.isIso_toWithin`: a basis of `V` identifies the two spaces.
* `HigherBord.PBord.isColimitWithinCocone`: the space of bordisms is the colimit of these parts.
* `HigherBord.PBord.isWeakEquivalence_homotopyColimit`: it is their homotopy colimit.
-/

open CategoryTheory Opposite Limits HigherCat

noncomputable section

namespace HigherBord

variable {r s n d l m : ℕ} {k k' : Fin d → ℕ}

/-- The map of total spaces of a linear map `ℝ^r → ℝ^∞`. -/
def Total.along (e : (Fin r → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ)) (x : Total r d l) : TotalInf d l :=
  (⇑(e x.1), x.2)

/-- The map of total spaces of an injective linear map is injective. -/
theorem Total.along_injective {e : (Fin r → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ)} (he : Function.Injective e) :
    Function.Injective (Total.along (d := d) (l := l) e) := fun _ _ h =>
  Prod.ext (he (DFunLike.coe_injective (congrArg Prod.fst h))) (congrArg Prod.snd h :)

/-- The inclusion of `ℝ^r` in `ℝ^∞`: a vector is extended by zero. -/
def extendZeroLinear (r : ℕ) : (Fin r → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) :=
  Finsupp.lmapDomain ℝ ℝ Fin.val ∘ₗ (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin r)).symm.toLinearMap

theorem coe_extendZeroLinear (v : Fin r → ℝ) : ⇑(extendZeroLinear r v) = extendZero r v := by
  funext i
  unfold extendZero
  split_ifs with h
  · exact Finsupp.mapDomain_apply Fin.val_injective _ (⟨i, h⟩ : Fin r)
  · exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ => h (hj ▸ j.2)

theorem extendZeroLinear_injective (r : ℕ) : Function.Injective (extendZeroLinear r) :=
  fun v w h => extendZero_injective r <| by rw [← coe_extendZeroLinear, h, coe_extendZeroLinear]

theorem Total.along_extendZeroLinear :
    Total.along (d := d) (l := l) (extendZeroLinear r) = Total.toInf :=
  funext fun x => Prod.ext (coe_extendZeroLinear x.1) rfl

/-- A linear map `ℝ^r → ℝ^∞` has its values in some `ℝ^N`. -/
theorem exists_forall_mem_range_extendZeroLinear (e : (Fin r → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ)) :
    ∃ N, ∀ x, e x ∈ LinearMap.range (extendZeroLinear N) := by
  obtain ⟨N, hN⟩ :=
    (Finset.univ.biUnion fun i => (e (Pi.single i 1)).support).exists_nat_subset_range
  refine ⟨N, fun x => ⟨fun j => e x j, ?_⟩⟩
  refine DFunLike.coe_injective ((coe_extendZeroLinear _).trans (funext fun j => ?_))
  unfold extendZero
  split_ifs with h
  · rfl
  · have h0 : Finsupp.lapply j ∘ₗ e = 0 := LinearMap.pi_ext' fun i => LinearMap.ext_ring (by
      by_contra hi
      exact h (Finset.mem_range.1 (hN (Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.2 hi⟩))))
    exact (LinearMap.congr_fun h0 x).symm

namespace PBordSimplex

/-- The image of a simplex of bordisms embedded in `ℝ^r × ℝ^d` under an injective linear map
`ℝ^r → ℝ^s`. -/
def push (σ : PBordSimplex r n d k l) (b : (Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ))
    (hb : Function.Injective b) : PBordSimplex s n d k l :=
  (σ.isFamily.image (fun x => b x.1)
    (fun x _ => ⟨b.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _),
      ContinuousLinearMap.contDiff _, fun u hu => by
        rw [ContinuousLinearMap.fderiv] at hu
        exact hb (hu.trans b.map_zero.symm), .of_forall fun _ => rfl⟩)
    fun x _ y _ h => Prod.ext (hb (congrArg Prod.fst h)) (congrArg Prod.snd h :)).toPBord (by
      rw [Set.image_image]
      exact (Set.image_image b Prod.fst σ.M) ▸
        b.toContinuousLinearMap.lipschitz.isBounded_image σ.isBounded)

variable {e : (Fin r → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ)} {i : (Fin s → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ)}
  (he : Function.Injective e) (hi : Function.Injective i)

include he hi in
/-- The image under a linear map into the range of another one is an image under that one. -/
theorem exists_along_image_eq (σ : PBordSimplex r n d k l) (h : ∀ x, e x ∈ LinearMap.range i) :
    ∃ τ : PBordSimplex s n d k l, τ.I = σ.I ∧ Total.along i '' τ.M = Total.along e '' σ.M := by
  have hc := LinearMap.codRestrictOfInjective_comp_apply e i hi h
  refine ⟨σ.push (e.codRestrictOfInjective i hi h) (.of_comp (f := i) ?_), rfl,
    (Set.image_image _ _ _).trans (Set.image_congr fun x _ =>
      Prod.ext (congrArg DFunLike.coe (hc x.1)) rfl)⟩
  rwa [(funext hc : i ∘ _ = e)]

/-- The image of a simplex of bordisms embedded in `ℝ^r × ℝ^d` under an injective linear map
`ℝ^r → ℝ^∞`. -/
def along (σ : PBordSimplex r n d k l) : StablePBordSimplex n d k l :=
  ⟨(σ.I, Total.along e '' σ.M), by
    obtain ⟨N, hN⟩ := exists_forall_mem_range_extendZeroLinear e
    obtain ⟨τ, hI, hM⟩ := σ.exists_along_image_eq he (extendZeroLinear_injective N) hN
    exact ⟨N, τ, hI, Total.along_extendZeroLinear ▸ hM⟩⟩

theorem along_spatial (σ : PBordSimplex r n d k l) (f : Fin (m + 1) → Fin (l + 1)) :
    (σ.spatial f).along he = (σ.along he).spatial f := by
  refine Subtype.ext (Prod.ext rfl (Set.Subset.antisymm ?_ ?_))
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨Total.map f x, hx, rfl⟩
  · rintro y ⟨x, hx, hxy⟩
    have h : Total.map f (x.1, y.2) = x := Prod.ext rfl (congrArg Prod.snd hxy).symm
    exact ⟨(x.1, y.2), h.symm ▸ hx, Prod.ext (congrArg Prod.fst hxy :) rfl⟩

theorem along_reindex (σ : PBordSimplex r n d k l)
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) :
    (σ.reindex g).along he = (σ.along he).reindex g :=
  Subtype.ext (Prod.ext rfl (Set.image_inter_preimage (Total.along e) σ.M
    (Prod.snd ⁻¹' boxFamily fun i => (σ.I i).reindex (g i))))

theorem along_injective :
    Function.Injective (along he : PBordSimplex r n d k l → StablePBordSimplex n d k l) :=
  fun _ _ h => PBordSimplex.ext (congrArg (fun p => p.1.1) h)
    ((Total.along_injective he).image_injective (congrArg (fun p => p.1.2) h))

end PBordSimplex

namespace PBord

variable {V : Submodule ℝ (ℕ →₀ ℝ)}

/-- The embedding of `ℝ^r` in `ℝ^∞` given by a basis of a subspace. -/
abbrev ofBasis (e : (Fin r → ℝ) ≃ₗ[ℝ] V) : (Fin r → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) :=
  V.subtype ∘ₗ e.toLinearMap

theorem ofBasis_injective (e : (Fin r → ℝ) ≃ₗ[ℝ] V) : Function.Injective (ofBasis e) :=
  V.subtype_injective.comp e.injective

theorem mem_range_ofBasis (e : (Fin r → ℝ) ≃ₗ[ℝ] V) {v : ℕ →₀ ℝ} (h : v ∈ V) :
    v ∈ LinearMap.range (ofBasis e) :=
  ⟨e.symm ⟨v, h⟩, congrArg Subtype.val (e.apply_symm_apply ⟨v, h⟩)⟩

/-- A simplex of bordisms is embedded in `V × ℝ^d`, for a finite-dimensional subspace `V` of `ℝ^∞`,
when it is the image of one embedded in `ℝ^r × ℝ^d` under a linear isomorphism `ℝ^r ≅ V`. -/
def IsWithin (V : Submodule ℝ (ℕ →₀ ℝ)) (p : StablePBordSimplex n d k l) : Prop :=
  ∃ (r : ℕ) (e : (Fin r → ℝ) ≃ₗ[ℝ] V) (σ : PBordSimplex r n d k l),
    σ.along (ofBasis_injective e) = p

/-- The space of bordisms embedded in `V × ℝ^d`, as a part of the space of all bordisms. -/
def within (n d : ℕ) (V : Submodule ℝ (ℕ →₀ ℝ)) : (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    ({ obj := fun L => {p | IsWithin V p}
       map := fun f _ ⟨r, e, σ, h⟩ => ⟨r, e, σ.spatial f.unop.toOrderHom,
         h ▸ σ.along_spatial (ofBasis_injective e) f.unop.toOrderHom⟩ } :
      ((PBord n d).obj K).Subcomplex)
  map g :=
    { app := fun L => ↾fun p => ⟨((PBord n d).map g).app L p.1, by
        obtain ⟨_, r, e, σ, rfl⟩ := p
        exact ⟨r, e, σ.reindex fun i => (g.unop i).toOrderHom,
          σ.along_reindex (ofBasis_injective e) fun i => (g.unop i).toOrderHom⟩⟩ }
  map_id K := by
    ext L p
    exact Subtype.ext p.1.reindex_id
  map_comp g h := by
    ext L p
    exact Subtype.ext (p.1.reindex_comp (fun i => (g.unop i).toOrderHom)
      fun i => (h.unop i).toOrderHom).symm

/-- The map of a linear isomorphism `ℝ^r ≅ V` on the bordisms embedded in `ℝ^r × ℝ^d`. -/
def toWithin (e : (Fin r → ℝ) ≃ₗ[ℝ] V) : PBordV r n d ⟶ within n d V where
  app K :=
    { app := fun L => ↾fun σ => ⟨PBordSimplex.along (ofBasis_injective e) σ, r, e, σ, rfl⟩
      naturality := fun L L' f => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext
        (PBordSimplex.along_spatial (ofBasis_injective e) σ f.unop.toOrderHom) }
  naturality K K' g := by
    ext L σ
    exact Subtype.ext (PBordSimplex.along_reindex (ofBasis_injective e) σ
      fun i => (g.unop i).toOrderHom)

theorem exists_along_eq {e : (Fin r → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ)} (he : Function.Injective e)
    (σ : PBordSimplex r n d k l) (h : ∀ x, e x ∈ V) (e' : (Fin s → ℝ) ≃ₗ[ℝ] V) :
    ∃ τ : PBordSimplex s n d k l, τ.along (ofBasis_injective e') = σ.along he :=
  (σ.exists_along_image_eq he (ofBasis_injective e') fun x => mem_range_ofBasis e' (h x)).imp
    fun _ h => Subtype.ext (Prod.ext h.1 h.2)

/-- A basis of `V` identifies the bordisms embedded in `V × ℝ^d` with those embedded in
`ℝ^r × ℝ^d`. -/
theorem isIso_toWithin (e : (Fin r → ℝ) ≃ₗ[ℝ] V) : IsIso (toWithin (n := n) (d := d) e) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun K => (NatTrans.isIso_iff_isIso_app _).2 fun L =>
    (isIso_iff_bijective _).2 ⟨fun σ τ h => PBordSimplex.along_injective (ofBasis_injective e)
      (congrArg Subtype.val h), ?_⟩
  rintro ⟨_, s, e', σ, rfl⟩
  obtain ⟨τ, hτ⟩ := exists_along_eq (ofBasis_injective e') σ (fun x => (e' x).2) e
  exact ⟨τ, Subtype.ext hτ⟩

/-- The bordisms embedded along a linear map into `V` are embedded in `V × ℝ^d`. -/
theorem isWithin_along (hV : V.FG) {e : (Fin r → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ)} (he : Function.Injective e)
    (h : ∀ x, e x ∈ V) (σ : PBordSimplex r n d k l) : IsWithin V (σ.along he) := by
  have : Module.Finite ℝ V := Module.Finite.iff_fg.2 hV
  have : Module.Free ℝ V := .of_divisionRing ℝ V
  exact ⟨_, (Module.finBasis ℝ V).equivFun.symm, exists_along_eq he σ h _⟩

/-- The spaces of bordisms embedded in `V × ℝ^d` as a diagram on the finite-dimensional subspaces
`V` of `ℝ^∞`. -/
def withinFunctor (n d : ℕ) :
    {V : Submodule ℝ (ℕ →₀ ℝ) // V.FG} ⥤ (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj V := within n d V.1
  map {V W} f :=
    { app := fun K => { app := fun L => ↾fun p => ⟨p.1, by
        obtain ⟨_, r, e, σ, rfl⟩ := p
        exact isWithin_along W.2 (ofBasis_injective e) (fun x => leOfHom f (e x).2) σ⟩ } }

/-- The inclusions of the spaces of bordisms embedded in `V × ℝ^d` in the space of all bordisms. -/
def withinCocone (n d : ℕ) : Cocone (withinFunctor n d) where
  pt := PBord n d
  ι := { app := fun V => { app := fun K => { app := fun L => ↾Subtype.val } } }

/-- The space of bordisms is the colimit of the spaces of bordisms embedded in `V × ℝ^d` over the
finite-dimensional subspaces `V` of `ℝ^∞`. -/
def isColimitWithinCocone (n d : ℕ) : IsColimit (withinCocone n d) :=
  evaluationJointlyReflectsColimits _ fun K => evaluationJointlyReflectsColimits _ fun L =>
    Types.FilteredColimit.isColimitOf _ _
      (fun p => by
        obtain ⟨⟨I, M⟩, r, σ, hI, hM⟩ := p
        have h : (LinearMap.range (extendZeroLinear r)).FG := Module.Finite.iff_fg.1 inferInstance
        refine ⟨⟨_, h⟩, ⟨σ.along _, isWithin_along h (extendZeroLinear_injective r)
          (LinearMap.mem_range_self _) σ⟩, Subtype.ext (Prod.ext hI.symm ?_)⟩
        exact hM.symm.trans (congrArg (· '' σ.M) Total.along_extendZeroLinear.symm))
      fun V W x y h => ⟨⟨V.1 ⊔ W.1, V.2.sup W.2⟩, homOfLE le_sup_left, homOfLE le_sup_right,
        Subtype.ext h⟩

/-- **The space of bordisms is the homotopy colimit** of the spaces of bordisms embedded in
`V × ℝ^d` over the finite-dimensional subspaces `V` of `ℝ^∞`. -/
theorem isWeakEquivalence_homotopyColimit (n d : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homotopyColimit _).map
      (((evaluation _ _).obj K).mapCocone (withinCocone n d)).ι ≫
        homotopyColimit.toConst ((PBord n d).obj K)) :=
  homotopyColimit.isWeakEquivalence_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj K) (isColimitWithinCocone n d))

end PBord

end HigherBord

import Canon.Lemmas.Bordism.Higher.StableHomotopyColimit
import Canon.Lemmas.AdditionalLemmas.StrSegal.Stable

/-!
# The space of structured bordisms as a homotopy colimit over finite-dimensional subspaces

The bordisms with an `(X, E)`-structure embedded in `V × ℝ^d`, for a finite-dimensional subspace
`V` of `ℝ^∞`, form a part of the space of all structured bordisms, and a basis of `V` identifies
this part with the space of structured bordisms embedded in `ℝ^r × ℝ^d`.  The space of all
structured bordisms is the colimit and the homotopy colimit of these parts.

## Main definitions

* `HigherBord.PBordStr.within F E n d V`: the structured bordisms embedded in `V × ℝ^d`.
* `HigherBord.PBordStr.toWithin e`: the map from `AdditionalLemmas.StrSegal.PBordStrV F E r n d` given by
  a basis of `V`.
* `HigherBord.PBordStr.withinCocone F E n d`: the diagram of these parts and their inclusions.

## Main results

* `HigherBord.PBordStr.isIso_toWithin`: a basis of `V` identifies the two spaces.
* `HigherBord.PBordStr.isColimitWithinCocone`: the space of structured bordisms is the colimit of
  these parts.
* `HigherBord.PBordStr.isWeakEquivalence_homotopyColimit_withinCocone`: it is their homotopy
  colimit.
-/

open CategoryTheory Opposite Limits HigherCat Bundle

noncomputable section

namespace HigherBord

variable {r s n d l m : ℕ} {k k' : Fin d → ℕ} {X : Type} {F : Type} {E : X → Type}

theorem extendZero_val (v : Fin r → ℝ) : (fun i : Fin r => extendZero r v i) = v := by
  funext i
  simp [extendZero]

/-- The vertical tangent vectors of the image of a simplex of bordisms under a linear map. -/
theorem PBordSimplex.mem_verticalSpace_push (σ : PBordSimplex r n d k l)
    {b : (Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ)} (hb : Function.Injective b) {x : Total r d l} (hx : x ∈ σ.M)
    (v : (Fin s → ℝ) × (Fin d → ℝ)) : v ∈ verticalSpace (σ.push b hb).M (b x.1, x.2) ↔
      ∃ w ∈ verticalSpace σ.M x, (b w.1, w.2) = v := by
  let L : Ambient r d l →L[ℝ] (Fin s → ℝ) :=
    b.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _)
  have hL (y u) (hu : fderiv ℝ L y (u, 0, 0) = 0) : u = 0 := by
    rw [ContinuousLinearMap.fderiv] at hu
    exact hb (hu.trans b.map_zero.symm)
  refine (σ.isFamily.verticalSpace_image (fun x => b x.1)
    (fun x _ => ⟨L, L.contDiff, hL _, .of_forall fun _ => rfl⟩)
    (fun x _ y _ h => Prod.ext (hb (congrArg Prod.fst h)) (congrArg Prod.snd h :)) hx
    L.contDiff (hL _) (.of_forall fun _ => rfl) v).trans ?_
  simp only [L.fderiv, Prod.ext_iff]
  rfl

/-- The map of graph spaces of a linear map `ℝ^r → ℝ^∞`, applied to the first `r` coordinates. -/
def GraphInf.along (e : (Fin r → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ)) (z : GraphInf F E d l) : GraphInf F E d l :=
  (((⇑(e fun i => z.1.1.1 i), z.1.1.2), ⇑(e fun i => z.1.2.1 i), z.1.2.2), z.2)

theorem GraphInf.along_along {e : (Fin r → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ)} {i : (Fin s → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ)}
    {b : (Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ)} (h : ∀ v, i (b v) = e v) (z : GraphInf F E d l) :
    along i (along (extendZeroLinear s ∘ₗ b) z) = along e z := by
  simp only [along, LinearMap.comp_apply, coe_extendZeroLinear, extendZero_val, h]

/-- The map of graph spaces of an injective linear map is injective on the points with vanishing
further coordinates. -/
theorem GraphInf.injOn_along {e : (Fin r → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ)} (he : Function.Injective e) :
    Set.InjOn (along e) {z : GraphInf F E d l | along (extendZeroLinear r) z = z} :=
  fun z hz z' hz' h => by
    have h₁ := he (DFunLike.coe_injective (congrArg (fun z => z.1.1.1) h))
    have h₂ := he (DFunLike.coe_injective (congrArg (fun z => z.1.2.1) h))
    have h₃ : z.1.1.2 = z'.1.1.2 := congrArg (fun z => z.1.1.2) h
    have h₄ : z.1.2.2 = z'.1.2.2 := congrArg (fun z => z.1.2.2) h
    have h₅ : z.2 = z'.2 := congrArg (fun z => z.2) h
    rw [← hz, ← hz', along, h₁, h₂, h₃, h₄, h₅]
    rfl

variable [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

namespace StrSimplex

/-- A structured simplex embedded in `ℝ^r × ℝ^d` has an image under an injective linear map
`ℝ^r → ℝ^s`. -/
theorem exists_graphInf_eq_along (σ : StrSimplex F E r n d k l)
    {b : (Fin r → ℝ) →ₗ[ℝ] (Fin s → ℝ)} (hb : Function.Injective b) :
    ∃ τ : StrSimplex F E s n d k l, τ.I = σ.I ∧
      τ.graphInf = GraphInf.along (extendZeroLinear s ∘ₗ b) '' σ.graphInf := by
  obtain ⟨c, hc⟩ := b.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hb)
  replace hc : ∀ v, c (b v) = v := fun v => LinearMap.congr_fun hc v
  have hcc : Continuous c := c.continuous_of_finiteDimensional
  set τ := σ.toPBordSimplex.push b hb with hτ
  have hp : ∀ x ∈ τ.M, ((c x.1, x.2) : Total r d l) ∈ σ.M ∧ b (c x.1) = x.1 := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [hc, and_true] using hx
  have hv : ∀ x ∈ τ.M, ∀ v ∈ verticalSpace τ.M x,
      ((c v.1, v.2) : (Fin r → ℝ) × (Fin d → ℝ)) ∈ verticalSpace σ.M (c x.1, x.2) ∧
        b (c v.1) = v.1 := by
    rintro _ ⟨x, hx, rfl⟩ v hv
    obtain ⟨w, hw, rfl⟩ := (σ.toPBordSimplex.mem_verticalSpace_push hb hx v).1 hv
    simpa only [hc, and_true] using hw
  have hw : ∀ x ∈ σ.M, ∀ w ∈ verticalSpace σ.M x, (b w.1, w.2) ∈ verticalSpace τ.M (b x.1, x.2) :=
    fun x hx w hw => (σ.toPBordSimplex.mem_verticalSpace_push hb hx _).2 ⟨w, hw, rfl⟩
  have hbij (x : τ.M) : Function.Bijective
      ((c.prodMap LinearMap.id).restrict fun v h => (hv x.1 x.2 v h).1) := by
    refine ⟨fun v v' h => ?_, fun w => ?_⟩
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
      exact Subtype.ext (Prod.ext ((hv _ x.2 _ v.2).2.symm.trans
        ((congrArg b h₁).trans (hv _ x.2 _ v'.2).2)) h₂)
    · have h := hw _ (hp _ x.2).1 _ w.2
      rw [(hp _ x.2).2] at h
      exact ⟨⟨_, h⟩, Subtype.ext (Prod.ext (hc _) rfl)⟩
  let φ (q : verticalBundle τ.M) : verticalBundle σ.M :=
    ⟨((c q.1.1.1, q.1.1.2), c q.1.2.1, q.1.2.2), (hp _ q.2.1).1, (hv _ q.2.1 _ q.2.2).1⟩
  have hφ : Function.Surjective φ := fun q =>
    ⟨⟨((b q.1.1.1, q.1.1.2), b q.1.2.1, q.1.2.2), ⟨_, q.2.1, rfl⟩, hw _ q.2.1 _ q.2.2⟩,
      Subtype.ext (Prod.ext (Prod.ext (hc _) rfl) (Prod.ext (hc _) rfl))⟩
  refine ⟨StrSimplex.ofContinuous τ (fun x => σ.base ⟨(c x.1.1, x.1.2), (hp x.1 x.2).1⟩) ?_
    (fun x => (LinearEquiv.ofBijective _ (hbij x)).trans
      (σ.triv ⟨(c x.1.1, x.1.2), (hp x.1 x.2).1⟩)) ?_, rfl, ?_⟩
  · exact σ.continuous_base.comp (Continuous.subtype_mk (by fun_prop) _)
  · exact σ.continuous_triv.comp (f := φ) (Continuous.subtype_mk (by fun_prop) _)
  · rw [graphInf, graphInf, ← Set.range_comp, ← hφ.range_comp]
    refine congrArg Set.range (funext fun q => Prod.ext (Prod.ext (Prod.ext ?_ rfl)
      (Prod.ext ?_ rfl)) rfl)
    · exact ((coe_extendZeroLinear _).trans (congrArg _
        ((congrArg b (extendZero_val _)).trans (hp _ q.2.1).2))).symm
    · exact ((coe_extendZeroLinear _).trans (congrArg _
        ((congrArg b (extendZero_val _)).trans (hv _ q.2.1 _ q.2.2).2))).symm

variable {e : (Fin r → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ)} {i : (Fin s → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ)}
  (he : Function.Injective e) (hi : Function.Injective i)

include he hi in
/-- The image under a linear map into the range of another one is an image under that one. -/
theorem exists_along_image_eq (σ : StrSimplex F E r n d k l) (h : ∀ x, e x ∈ LinearMap.range i) :
    ∃ τ : StrSimplex F E s n d k l, τ.I = σ.I ∧
      GraphInf.along i '' τ.graphInf = GraphInf.along e '' σ.graphInf := by
  have hc := LinearMap.codRestrictOfInjective_comp_apply e i hi h
  obtain ⟨τ, hI, hG⟩ := σ.exists_graphInf_eq_along (b := e.codRestrictOfInjective i hi h)
    (.of_comp (f := i) (by rwa [(funext hc : i ∘ _ = e)]))
  exact ⟨τ, hI, hG ▸ (Set.image_image _ _ _).trans
    (Set.image_congr fun z _ => GraphInf.along_along hc z)⟩

/-- The graph of a structured simplex embedded in `ℝ^r × ℝ^d` lies in the first `r` coordinates. -/
theorem along_of_mem_graphInf (σ : StrSimplex F E r n d k l) {z : GraphInf F E d l}
    (hz : z ∈ σ.graphInf) : GraphInf.along (extendZeroLinear r) z = z := by
  obtain ⟨q, rfl⟩ := hz
  simp only [GraphInf.along, Total.toInf, coe_extendZeroLinear, extendZero_val]

/-- The image of a structured simplex embedded in `ℝ^r × ℝ^d` under an injective linear map
`ℝ^r → ℝ^∞`. -/
def along (σ : StrSimplex F E r n d k l) : StableStrSimplex F E n d k l :=
  ⟨(σ.I, GraphInf.along e '' σ.graphInf), by
    obtain ⟨N, hN⟩ := exists_forall_mem_range_extendZeroLinear e
    obtain ⟨τ, hI, hG⟩ := σ.exists_along_image_eq he (extendZeroLinear_injective N) hN
    exact ⟨N, τ, hI, hG ▸ ((Set.image_congr fun z => τ.along_of_mem_graphInf).trans
      (Set.image_id' _)).symm⟩⟩

theorem along_spatial (σ : StrSimplex F E r n d k l) (f : Fin (m + 1) → Fin (l + 1)) :
    (σ.spatial f).along he = (σ.along he).spatial f := by
  refine Subtype.ext (Prod.ext rfl ((congrArg (GraphInf.along e '' ·) (σ.graphInf_spatial f)).trans
    (Set.Subset.antisymm ?_ ?_)))
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, hz, rfl⟩
  · rintro z ⟨y, hy, hyz⟩
    refine ⟨(((y.1.1.1, y.1.1.2.1, z.1.1.2.2), y.1.2), y.2), ?_, Prod.ext (Prod.ext (Prod.ext
      (congrArg (fun z => z.1.1.1) hyz) (Prod.ext (congrArg (fun z => z.1.1.2.1) hyz) rfl))
      (congrArg (fun z => z.1.2) hyz)) (congrArg (fun z => z.2) hyz)⟩
    have h : GraphInf.map f (((y.1.1.1, y.1.1.2.1, z.1.1.2.2), y.1.2), y.2) = y :=
      Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl
        (congrArg (fun z => z.1.1.2.2) hyz).symm)) rfl) rfl
    exact Set.mem_preimage.2 (h.symm ▸ hy)

theorem along_reindex (σ : StrSimplex F E r n d k l)
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) :
    (σ.reindex g).along he = (σ.along he).reindex g :=
  Subtype.ext (Prod.ext rfl ((congrArg _ (σ.graphInf_reindex g)).trans
    (Set.image_inter_preimage (GraphInf.along e) σ.graphInf
      {z | z.1.1.2 ∈ boxFamily fun i => (σ.I i).reindex (g i)})))

theorem along_injective :
    Function.Injective (along he : StrSimplex F E r n d k l → StableStrSimplex F E n d k l) :=
  fun σ τ h => AdditionalLemmas.StrSegal.ext_graphInf (congrArg (fun p => p.1.1) h)
    (((GraphInf.injOn_along he).image_eq_image_iff (fun _ => σ.along_of_mem_graphInf)
      fun _ => τ.along_of_mem_graphInf).1 (congrArg (fun p => p.1.2) h))

end StrSimplex

namespace PBordStr

open AdditionalLemmas.StrSegal PBord

variable {V : Submodule ℝ (ℕ →₀ ℝ)}

/-- A simplex of structured bordisms is embedded in `V × ℝ^d`, for a finite-dimensional subspace `V`
of `ℝ^∞`, when it is the image of one embedded in `ℝ^r × ℝ^d` under a linear isomorphism
`ℝ^r ≅ V`. -/
def IsWithin (V : Submodule ℝ (ℕ →₀ ℝ)) (p : StableStrSimplex F E n d k l) : Prop :=
  ∃ (r : ℕ) (e : (Fin r → ℝ) ≃ₗ[ℝ] V) (σ : StrSimplex F E r n d k l),
    σ.along (ofBasis_injective e) = p

variable (F E) in
/-- The space of structured bordisms embedded in `V × ℝ^d`, as a part of the space of all structured
bordisms. -/
def within (n d : ℕ) (V : Submodule ℝ (ℕ →₀ ℝ)) : (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    ({ obj := fun L => {p | IsWithin V p}
       map := fun f _ ⟨r, e, σ, h⟩ => ⟨r, e, σ.spatial f.unop.toOrderHom,
         h ▸ σ.along_spatial (ofBasis_injective e) f.unop.toOrderHom⟩ } :
      ((PBordStr F E n d).obj K).Subcomplex)
  map g :=
    { app := fun L => ↾fun p => ⟨((PBordStr F E n d).map g).app L p.1, by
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

/-- The map of a linear isomorphism `ℝ^r ≅ V` on the structured bordisms embedded in `ℝ^r × ℝ^d`. -/
def toWithin (e : (Fin r → ℝ) ≃ₗ[ℝ] V) : PBordStrV F E r n d ⟶ within F E n d V where
  app K :=
    { app := fun L => ↾fun σ => ⟨StrSimplex.along (ofBasis_injective e) σ, r, e, σ, rfl⟩
      naturality := fun L L' f => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext
        (StrSimplex.along_spatial (ofBasis_injective e) σ f.unop.toOrderHom) }
  naturality K K' g := by
    ext L σ
    exact Subtype.ext (StrSimplex.along_reindex (ofBasis_injective e) σ
      fun i => (g.unop i).toOrderHom)

theorem exists_along_eq {e : (Fin r → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ)} (he : Function.Injective e)
    (σ : StrSimplex F E r n d k l) (h : ∀ x, e x ∈ V) (e' : (Fin s → ℝ) ≃ₗ[ℝ] V) :
    ∃ τ : StrSimplex F E s n d k l, τ.along (ofBasis_injective e') = σ.along he :=
  (σ.exists_along_image_eq he (ofBasis_injective e') fun x => mem_range_ofBasis e' (h x)).imp
    fun _ h => Subtype.ext (Prod.ext h.1 h.2)

/-- A basis of `V` identifies the structured bordisms embedded in `V × ℝ^d` with those embedded in
`ℝ^r × ℝ^d`. -/
theorem isIso_toWithin (e : (Fin r → ℝ) ≃ₗ[ℝ] V) :
    IsIso (toWithin (F := F) (E := E) (n := n) (d := d) e) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun K => (NatTrans.isIso_iff_isIso_app _).2 fun L =>
    (isIso_iff_bijective _).2 ⟨fun σ τ h => StrSimplex.along_injective (ofBasis_injective e)
      (congrArg Subtype.val h), ?_⟩
  rintro ⟨_, s, e', σ, rfl⟩
  obtain ⟨τ, hτ⟩ := exists_along_eq (ofBasis_injective e') σ (fun x => (e' x).2) e
  exact ⟨τ, Subtype.ext hτ⟩

/-- The structured bordisms embedded along a linear map into `V` are embedded in `V × ℝ^d`. -/
theorem isWithin_along (hV : V.FG) {e : (Fin r → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ)} (he : Function.Injective e)
    (h : ∀ x, e x ∈ V) (σ : StrSimplex F E r n d k l) : IsWithin V (σ.along he) := by
  have : Module.Finite ℝ V := Module.Finite.iff_fg.2 hV
  have : Module.Free ℝ V := .of_divisionRing ℝ V
  exact ⟨_, (Module.finBasis ℝ V).equivFun.symm, exists_along_eq he σ h _⟩

variable (F E)

/-- The spaces of structured bordisms embedded in `V × ℝ^d` as a diagram on the finite-dimensional
subspaces `V` of `ℝ^∞`. -/
def withinFunctor (n d : ℕ) :
    {V : Submodule ℝ (ℕ →₀ ℝ) // V.FG} ⥤ (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj V := within F E n d V.1
  map {V W} f :=
    { app := fun K => { app := fun L => ↾fun p => ⟨p.1, by
        obtain ⟨_, r, e, σ, rfl⟩ := p
        exact isWithin_along W.2 (ofBasis_injective e) (fun x => leOfHom f (e x).2) σ⟩ } }

/-- The inclusions of the spaces of structured bordisms embedded in `V × ℝ^d` in the space of all
structured bordisms. -/
def withinCocone (n d : ℕ) : Cocone (withinFunctor F E n d) where
  pt := PBordStr F E n d
  ι := { app := fun V => { app := fun K => { app := fun L => ↾Subtype.val } } }

/-- The space of structured bordisms is the colimit of the spaces of structured bordisms embedded in
`V × ℝ^d` over the finite-dimensional subspaces `V` of `ℝ^∞`. -/
def isColimitWithinCocone (n d : ℕ) : IsColimit (withinCocone F E n d) :=
  evaluationJointlyReflectsColimits _ fun K => evaluationJointlyReflectsColimits _ fun L =>
    Types.FilteredColimit.isColimitOf _ _
      (fun p => by
        obtain ⟨⟨I, M⟩, r, σ, hI, hM⟩ := p
        have h : (LinearMap.range (extendZeroLinear r)).FG := Module.Finite.iff_fg.1 inferInstance
        refine ⟨⟨_, h⟩, ⟨σ.along _, isWithin_along h (extendZeroLinear_injective r)
          (LinearMap.mem_range_self _) σ⟩, Subtype.ext (Prod.ext hI.symm ?_)⟩
        exact hM.symm.trans ((Set.image_congr fun z => σ.along_of_mem_graphInf).trans
          (Set.image_id' _)).symm)
      fun V W x y h => ⟨⟨V.1 ⊔ W.1, V.2.sup W.2⟩, homOfLE le_sup_left, homOfLE le_sup_right,
        Subtype.ext h⟩

/-- **The space of structured bordisms is the homotopy colimit** of the spaces of structured
bordisms embedded in `V × ℝ^d` over the finite-dimensional subspaces `V` of `ℝ^∞`. -/
theorem isWeakEquivalence_homotopyColimit_withinCocone (n d : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homotopyColimit _).map
      (((evaluation _ _).obj K).mapCocone (withinCocone F E n d)).ι ≫
        homotopyColimit.toConst ((PBordStr F E n d).obj K)) :=
  homotopyColimit.isWeakEquivalence_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj K) (isColimitWithinCocone F E n d))

end PBordStr

end HigherBord

import Canon.AlgebraicGeometry.Adic.ValuedSpace
import Canon.Lemmas.AdicSpace.GlobalSections
import Canon.Models.SheafyHuberPairs
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.SheafOfFunctions
import Mathlib.Topology.UniformSpace.Pi

/-!
# Tests for the category `(V)` of valued locally ringed spaces

* Properties of every object: the valuation at a point is less than `1` on the scalars of norm
  less than `1` (so it is never the trivial valuation), no ring of sections over a nonempty open
  set is discrete, and the ring of sections over a union is a closed topological subring of the
  product of the rings of sections over the pieces. The rings of sections are complete: an
  embedding of one as a topological subring of a Hausdorff topological ring has closed range.
  The valuations are continuous on local sections: a section whose powers tend to `0` has
  value less than `1` at every point of its open set. The restriction maps are `k`-linear.
* Properties of every morphism: it preserves the sections of valuation at most `1`, its maps of
  sections are continuous homomorphisms of `k`-algebras in Mathlib's sense, and an isomorphism
  induces a homeomorphism of the rings of global sections.
* Examples: a discrete space with the functions into a complete local topological `k`-algebra
  with a continuous valuation (`ofFunctions`), in particular the one-point space of a complete
  nonarchimedean extension field `K` of `k` with the valuation `c ↦ ‖c‖` (`point`) and the space
  with two such points (`twoPoints`); the morphisms `f ↦ g ∘ f ∘ φ` between them
  (`ofFunctionsHom`), in particular from the point of `K` to the point of `k`, and the inclusion
  of a point in the space with two points, whose map of sections is not injective.
* An affinoid example: the adic spectrum of `(ℚ₂, ℤ₂)` is an object of `(V)` over `ℚ₂`. There is
  an object whose space is homeomorphic to `Spa(ℚ₂, ℤ₂)`, whose topological ring of global
  sections is that of the structure presheaf of `Spa(ℚ₂, ℤ₂)`, compatibly with the maps from
  `ℚ₂`, whose valuation at a point compares two scalars as that point of the adic spectrum does,
  and in whose stalks the germs of valuation `0` are the non-units.
* A morphism of locally ringed spaces that is not a morphism of `(V)`: one induced by a ring
  endomorphism that moves a scalar of `k`.
-/

namespace AlgebraicGeometry

namespace ValuedSpaceOver

namespace Test

universe u v

open CategoryTheory TopologicalSpace Opposite Topology

variable (X : Type u) [TopologicalSpace X] (K : Type u) [CommRing K]

/-- The presheaf of all `K`-valued functions on the open sets of `X`, as commutative rings. -/
abbrev fnPresheaf : TopCat.Presheaf CommRingCat.{u} (TopCat.of X) where
  obj U := CommRingCat.of (U.unop → K)
  map {U V} i := CommRingCat.ofHom
    (RingHom.pi fun x : V.unop => Pi.evalRingHom (fun _ : U.unop => K) ⟨x.1, i.unop.le x.2⟩)

theorem fnPresheaf_isSheaf : (fnPresheaf X K).IsSheaf :=
  (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat) (fnPresheaf X K)).2
    (TopCat.Presheaf.isSheaf_of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl) :
        TopCat.presheafToTypes (TopCat.of X) (fun _ => K) ≅ fnPresheaf X K ⋙ forget CommRingCat)
      (TopCat.Presheaf.toTypes_isSheaf (TopCat.of X) fun _ => K))

variable {X K}

/-- The value at `x` of the germ of a function at `x`. -/
noncomputable def stalkEval (x : X) : (fnPresheaf X K).stalk x ⟶ CommRingCat.of K :=
  Limits.colimit.desc ((OpenNhds.inclusion (X := TopCat.of X) x).op ⋙ fnPresheaf X K)
    { pt := CommRingCat.of K
      ι :=
        { app := fun U => CommRingCat.ofHom
            (Pi.evalRingHom (fun _ : (unop U).1 => K) ⟨x, (unop U).2⟩)
          naturality := fun _ _ _ => rfl } }

theorem germ_stalkEval (x : X) (U : Opens (TopCat.of X)) (hx : x ∈ U) :
    (fnPresheaf X K).germ U x hx ≫ stalkEval x =
      CommRingCat.ofHom (Pi.evalRingHom (fun _ : U => K) ⟨x, hx⟩) := by
  unfold stalkEval TopCat.Presheaf.germ
  exact Limits.colimit.ι_desc _ _

theorem stalkEval_germ (x : X) (U : Opens (TopCat.of X)) (hx : x ∈ U) (s : U → K) :
    stalkEval x ((fnPresheaf X K).germ U x hx s) = s ⟨x, hx⟩ := by
  rw [← ConcreteCategory.comp_apply, germ_stalkEval]
  rfl

theorem stalkEval_bijective [DiscreteTopology X] (x : X) :
    Function.Bijective (stalkEval (K := K) x) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨U, hxU, s, rfl⟩ := (fnPresheaf X K).exists_germ_eq t
    rw [stalkEval_germ] at ht
    let W : Opens (TopCat.of X) := ⟨{x}, isOpen_discrete _⟩
    have hW : W ≤ U := fun y hy => (show y = x from hy) ▸ hxU
    have h0 : ((fnPresheaf X K).map (homOfLE hW).op).hom s = 0 := by
      funext y
      have hy : y.1 = x := y.2
      exact (congrArg s (Subtype.ext hy : (⟨y.1, hW y.2⟩ : U) = ⟨x, hxU⟩)).trans ht
    rw [← (fnPresheaf X K).germ_res_apply (homOfLE hW) x rfl s]
    exact (congrArg _ h0).trans (map_zero _)
  · intro a
    exact ⟨(fnPresheaf X K).germ ⊤ x trivial fun _ => a, stalkEval_germ x ⊤ trivial _⟩

/-- The ring of germs at a point of a discrete space is `K`. -/
noncomputable def stalkEquiv [DiscreteTopology X] (x : X) : (fnPresheaf X K).stalk x ≃+* K :=
  RingEquiv.ofBijective (stalkEval x).hom (stalkEval_bijective x)

variable (X K) in
/-- The locally ringed space of all functions on a discrete space with values in a local
ring. -/
noncomputable abbrev fnSpace [DiscreteTopology X] [IsLocalRing K] : LocallyRingedSpace.{u} where
  carrier := TopCat.of X
  presheaf := fnPresheaf X K
  IsSheaf := fnPresheaf_isSheaf X K
  isLocalRing x := (stalkEquiv (K := K) x).symm.isLocalRing


section fnHom

variable {X X' : Type u} [TopologicalSpace X] [DiscreteTopology X] [TopologicalSpace X']
  [DiscreteTopology X'] {K K' : Type u} [CommRing K] [IsLocalRing K] [CommRing K']
  [IsLocalRing K'] (φ : X → X') (g : K' →+* K)

/-- The morphism of presheafed spaces `f ↦ g ∘ f ∘ φ` from the functions on `X` with values in
`K` to the functions on `X'` with values in `K'`, for a map `φ : X → X'` of discrete spaces and a
homomorphism `g : K' → K`. -/
def fnPresheafedHom :
    (fnSpace X K).toPresheafedSpace ⟶ (fnSpace X' K').toPresheafedSpace where
  base := TopCat.ofHom ⟨φ, continuous_of_discreteTopology⟩
  c :=
    { app := fun U => CommRingCat.ofHom (RingHom.pi fun y : (Opens.map
        (TopCat.ofHom (⟨φ, continuous_of_discreteTopology⟩ : C(X, X'))) |>.obj U.unop) =>
          g.comp (Pi.evalRingHom (fun _ : U.unop => K') ⟨φ y.1, y.2⟩))
      naturality := fun _ _ _ => rfl }

/-- The value at `x` of the image of a germ at `φ x` is the image under `g` of its value. -/
theorem stalkEval_fnPresheafedHom_stalkMap (x : X) (t : (fnPresheaf X' K').stalk (φ x)) :
    stalkEval x ((fnPresheafedHom φ g).stalkMap x t) = g (stalkEval (φ x) t) := by
  obtain ⟨U, hxU, s, rfl⟩ := (fnPresheaf X' K').exists_germ_eq t
  exact ((congrArg (stalkEval x)
    (PresheafedSpace.stalkMap_germ_apply (fnPresheafedHom φ g) U x hxU s)).trans
      (stalkEval_germ x _ hxU _)).trans (congrArg g (stalkEval_germ (φ x) U hxU s)).symm

/-- The morphism of locally ringed spaces `f ↦ g ∘ f ∘ φ`, for a local homomorphism `g`. -/
def fnHom [IsLocalHom g] : fnSpace X K ⟶ fnSpace X' K' where
  toHom := fnPresheafedHom φ g
  prop x := ⟨fun t ht => by
    have h : IsUnit (g (stalkEval (φ x) t)) :=
      stalkEval_fnPresheafedHom_stalkMap φ g x t ▸ ht.map (stalkEval x).hom
    exact (MulEquiv.isUnit_map (f := stalkEquiv (φ x))).1 (isUnit_of_map_unit g _ h)⟩

end fnHom

section ofFunctions

variable (k : Type u) [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k]
  (X : Type u) [TopologicalSpace X] [DiscreteTopology X]
  (K : Type u) [CommRing K] [IsLocalRing K] [TopologicalSpace K] [IsTopologicalRing K]
  [Algebra k K] [ContinuousSMul k K] [T2Space K]
  (hK : @CompleteSpace K (IsTopologicalAddGroup.rightUniformSpace K))
  {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
  (hv : ∀ γ : Γ₀ˣ, IsOpen {a | v a < γ})

theorem completeSpace_pi (ι : Type u) (K : Type u) [CommRing K] [TopologicalSpace K]
    [IsTopologicalRing K] (hK : @CompleteSpace K (IsTopologicalAddGroup.rightUniformSpace K)) :
    @CompleteSpace (ι → K) (IsTopologicalAddGroup.rightUniformSpace (ι → K)) := by
  let : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  have : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  rw [IsUniformAddGroup.rightUniformSpace_eq (G := ι → K)]
  infer_instance

/-- The discrete space `X` with the sheaf of all functions into a complete Hausdorff local
topological `k`-algebra `K`, and at each point the valuation `f ↦ v (f x)` for a valuation `v`
of `K` all of whose sets `{a | v a < γ}` are open. -/
noncomputable def ofFunctions : ValuedSpaceOver.{u, v} k where
  toLocallyRingedSpace := fnSpace X K
  topology U := inferInstanceAs (TopologicalSpace (U → K))
  isTopologicalRing U := inferInstanceAs (IsTopologicalRing (U → K))
  algebra U := inferInstanceAs (Algebra k (U → K))
  continuousSMul U := inferInstanceAs (ContinuousSMul k (U → K))
  t2Space U := inferInstanceAs (T2Space (U → K))
  completeSpace U := completeSpace_pi U K hK
  continuous_map i := continuous_pi fun x => continuous_apply _
  map_algebraMap i c := rfl
  topology_iSup V := by
    refine le_antisymm (le_iInf fun i => Continuous.le_induced
      (continuous_pi fun x => continuous_apply _)) ?_
    refine le_iInf fun y => ?_
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 y.2
    refine iInf_le_of_le i ?_
    refine (induced_mono (iInf_le _ (⟨y.1, hi⟩ : V i))).trans ?_
    rw [induced_compose]
    exact le_rfl
  Γ₀ _ := Γ₀
  valuation x := v.comap (stalkEval x).hom
  isOpen_valuation_lt x U hx γ := by
    have h : {f : U → K | v.comap (stalkEval x).hom ((fnPresheaf X K).germ U x hx f) < γ} =
        (fun f : U → K => f ⟨x, hx⟩) ⁻¹' {a | v a < γ} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Valuation.comap_apply]
      rw [← stalkEval_germ x U hx f]
    exact h ▸ (hv γ).preimage (continuous_apply _)

end ofFunctions

section ofFunctionsHom

variable {k : Type u} [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k]
  {X X' : Type u} [TopologicalSpace X] [DiscreteTopology X] [TopologicalSpace X']
  [DiscreteTopology X']
  {K K' : Type u} [CommRing K] [IsLocalRing K] [TopologicalSpace K] [IsTopologicalRing K]
  [Algebra k K] [ContinuousSMul k K] [T2Space K]
  [CommRing K'] [IsLocalRing K'] [TopologicalSpace K'] [IsTopologicalRing K']
  [Algebra k K'] [ContinuousSMul k K'] [T2Space K']
  {hK : @CompleteSpace K (IsTopologicalAddGroup.rightUniformSpace K)}
  {hK' : @CompleteSpace K' (IsTopologicalAddGroup.rightUniformSpace K')}
  {Γ₀ Γ₀' : Type v} [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₀']
  {v : Valuation K Γ₀} {v' : Valuation K' Γ₀'}
  {hv : ∀ γ : Γ₀ˣ, IsOpen {a | v a < γ}} {hv' : ∀ γ : Γ₀'ˣ, IsOpen {a | v' a < γ}}

/-- The morphism `f ↦ g ∘ f ∘ φ` of `(V)`, for a map `φ : X → X'` of discrete spaces and a
continuous local homomorphism of `k`-algebras `g : K' → K` along which the valuation of `K`
pulls back to a valuation equivalent to that of `K'`. -/
noncomputable def ofFunctionsHom (φ : X → X') (g : K' →A[k] K) [IsLocalHom (g : K' →+* K)]
    (hg : (v.comap (g : K' →+* K)).IsEquiv v') :
    ofFunctions k X K hK v hv ⟶ ofFunctions k X' K' hK' v' hv' :=
  ⟨fnHom φ (g : K' →+* K), fun V => continuous_pi fun y => g.continuous.comp (continuous_apply _),
    fun V c => funext fun y => g.commutes c, fun x r s => by
      have hr := stalkEval_fnPresheafedHom_stalkMap φ (g : K' →+* K) x r
      have hs := stalkEval_fnPresheafedHom_stalkMap φ (g : K' →+* K) x s
      have h := hg (stalkEval (φ x) r) (stalkEval (φ x) s)
      rw [Valuation.comap_apply, Valuation.comap_apply, ← hr, ← hs] at h
      exact h⟩

end ofFunctionsHom

section general

variable {k : Type u} [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k]

/-- At every point of every object of `(V)`, a scalar of norm less than `1` has valuation less
than `1`: the valuations of the stalks are never trivial on `k`. -/
theorem valuation_germ_algebraMap_lt_one (X : ValuedSpaceOver.{u, v} k) (x : X.carrier)
    (U : Opens X.carrier) (hx : x ∈ U) (c : k) (hc : ‖c‖ < 1) :
    X.valuation x (X.presheaf.germ U x hx (algebraMap k (X.presheaf.obj (op U)) c)) < 1 := by
  have hopen := (X.isOpen_valuation_lt x U hx 1).preimage
    (continuous_algebraMap k (X.presheaf.obj (op U)))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 (by simp)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hc
  have hcn : c ^ n ∈ Metric.ball (0 : k) ε := by simpa [norm_pow] using hn
  have hlt := hball hcn
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Units.val_one, map_pow] at hlt
  by_contra hge
  exact absurd hlt (not_lt.2 (one_le_pow₀ (not_lt.1 hge)))

/-- No ring of sections over a nonempty open set of an object of `(V)` is discrete. -/
theorem not_discreteTopology (X : ValuedSpaceOver.{u, v} k) (x : X.carrier)
    (U : Opens X.carrier) (hx : x ∈ U) : ¬ DiscreteTopology (X.presheaf.obj (op U)) := by
  intro hd
  have : Nontrivial (X.presheaf.obj (op U)) := (X.presheaf.germ U x hx).hom.domain_nontrivial
  have hopen : IsOpen ((algebraMap k (X.presheaf.obj (op U))) ⁻¹' {0}) :=
    (isOpen_discrete _).preimage (continuous_algebraMap k (X.presheaf.obj (op U)))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 (by simp)
  obtain ⟨c, hc0, hcε⟩ := NormedField.exists_norm_lt k hε
  have h0 : algebraMap k (X.presheaf.obj (op U)) c = 0 :=
    hball (by simpa [Metric.mem_ball] using hcε)
  exact (norm_pos_iff.1 hc0) ((algebraMap k (X.presheaf.obj (op U))).injective
    (h0.trans (map_zero _).symm))

/-- The structure sheaf of an object of `(V)` is a sheaf of Hausdorff topological rings: the
ring of sections over a union is, as a topological ring, the closed subring of the product of
the rings of sections over the pieces formed by the families that agree on the overlaps. -/
theorem isClosedEmbedding_restrict (X : ValuedSpaceOver.{u, v} k) {ι : Type u}
    (V : ι → Opens X.carrier) :
    IsClosedEmbedding fun (s : X.presheaf.obj (op (⨆ i, V i))) (i : ι) =>
      X.presheaf.map (homOfLE (le_iSup V i)).op s := by
  refine ⟨⟨⟨?_⟩, fun s t h => ?_⟩, ?_⟩
  · refine (X.topology_iSup V).trans ?_
    rw [Pi.topologicalSpace, induced_iInf]
    simp only [induced_compose]
    rfl
  · exact TopCat.Sheaf.eq_of_locally_eq X.sheaf V s t fun i => congrFun h i
  · have hrange : (Set.range fun (s : X.presheaf.obj (op (⨆ i, V i))) (i : ι) =>
        X.presheaf.map (homOfLE (le_iSup V i)).op s) =
        ⋂ i, ⋂ j, {t : ∀ i, X.presheaf.obj (op (V i)) |
          X.presheaf.map (Opens.infLELeft (V i) (V j)).op (t i) =
            X.presheaf.map (Opens.infLERight (V i) (V j)).op (t j)} := by
      ext t
      simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨s, rfl⟩ i j
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← X.presheaf.map_comp,
          ← X.presheaf.map_comp]
        rfl
      · intro ht
        obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing X.sheaf V t ht
        exact ⟨s, funext hs⟩
    rw [hrange]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((X.continuous_map (Opens.infLELeft (V i) (V j))).comp (continuous_apply i))
        ((X.continuous_map (Opens.infLERight (V i) (V j))).comp (continuous_apply j))

/-- A morphism of `(V)` preserves the sections of valuation at most `1`, in both directions:
`|φ^♯(s)(x)| ≤ 1` if and only if `|s(φ(x))| ≤ 1`. -/
theorem valuation_germ_app_le_one_iff {X Y : ValuedSpaceOver.{u, v} k} (f : X ⟶ Y)
    (x : X.carrier) (V : Opens Y.carrier) (hx : f.1.base x ∈ V) (s : Y.presheaf.obj (op V)) :
    X.valuation x (X.presheaf.germ ((Opens.map f.1.base).obj V) x hx (f.1.c.app (op V) s)) ≤ 1
      ↔ Y.valuation (f.1.base x) (Y.presheaf.germ V (f.1.base x) hx s) ≤ 1 := by
  rw [← LocallyRingedSpace.stalkMap_germ_apply f.1 V x hx s]
  exact (f.2.2.2 x).le_one_iff_le_one

variable (k) in
/-- The functor forgetting the topologies of the rings of sections and the valuations. -/
def forgetToLocallyRingedSpace : ValuedSpaceOver.{u, v} k ⥤ LocallyRingedSpace.{u} where
  obj X := X.toLocallyRingedSpace
  map f := f.1

/-- Composition and identities are those of locally ringed spaces: a morphism of `(V)` is
determined by its morphism of locally ringed spaces. -/
instance : (forgetToLocallyRingedSpace.{u, v} k).Faithful := ⟨fun h => Subtype.ext h⟩

/-- The map `𝒪_Y(V) → 𝒪_X(φ⁻¹ V)` of a morphism `φ` of `(V)` is a continuous homomorphism of
`k`-algebras, in Mathlib's sense. -/
def appContinuousAlgHom {X Y : ValuedSpaceOver.{u, v} k} (f : X ⟶ Y) (V : Opens Y.carrier) :
    Y.presheaf.obj (op V) →A[k] X.presheaf.obj (op ((Opens.map f.1.base).obj V)) where
  toRingHom := (f.1.c.app (op V)).hom
  commutes' := f.2.2.1 V
  cont := f.2.1 V

/-- An isomorphism of `(V)` induces a homeomorphism of the rings of global sections. -/
theorem isHomeomorph_appContinuousAlgHom_top_of_iso {X Y : ValuedSpaceOver.{u, v} k}
    (e : X ≅ Y) : IsHomeomorph (appContinuousAlgHom e.hom ⊤) := by
  have h₁ : ∀ s : X.presheaf.obj (op ⊤),
      (e.hom.1.c.app (op ⊤)).hom ((e.inv.1.c.app (op ⊤)).hom s) = s := fun s => by
    have h := congrArg (fun φ : X ⟶ X => LocallyRingedSpace.Γ.map φ.1.op s) e.hom_inv_id
    exact h
  have h₂ : ∀ s : Y.presheaf.obj (op ⊤),
      (e.inv.1.c.app (op ⊤)).hom ((e.hom.1.c.app (op ⊤)).hom s) = s := fun s => by
    have h := congrArg (fun φ : Y ⟶ Y => LocallyRingedSpace.Γ.map φ.1.op s) e.inv_hom_id
    exact h
  let h : Y.presheaf.obj (op ⊤) ≃ₜ X.presheaf.obj (op ((Opens.map e.hom.1.base).obj ⊤)) :=
    { toFun := appContinuousAlgHom e.hom ⊤
      invFun := appContinuousAlgHom e.inv ⊤
      left_inv := h₂
      right_inv := h₁
      continuous_toFun := e.hom.2.1 ⊤
      continuous_invFun := e.inv.2.1 ⊤ }
  exact h.isHomeomorph

end general

section point

variable (k : Type u) [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k]
  (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra k K]

/-- The valuation of `ofFunctions` at a point `x` is `f ↦ v (f x)`. -/
theorem ofFunctions_valuation_germ (X : Type u) [TopologicalSpace X] [DiscreteTopology X]
    (K : Type u) [CommRing K] [IsLocalRing K] [TopologicalSpace K] [IsTopologicalRing K]
    [Algebra k K] [ContinuousSMul k K] [T2Space K]
    (hK : @CompleteSpace K (IsTopologicalAddGroup.rightUniformSpace K))
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (hv : ∀ γ : Γ₀ˣ, IsOpen {a | v a < γ}) (x : X) (U : Opens (TopCat.of X)) (hx : x ∈ U)
    (s : U → K) :
    (ofFunctions k X K hK v hv).valuation x ((fnPresheaf X K).germ U x hx s) = v (s ⟨x, hx⟩) :=
  congrArg v (stalkEval_germ x U hx s)

/-- The one-point space of a complete nonarchimedean extension field `K` of `k`, with ring of
sections `K` and the valuation `c ↦ ‖c‖`, as for the adic spectrum of `K` with its ring of
elements of norm at most `1`. -/
noncomputable def point : ValuedSpaceOver.{u, 0} k :=
  ofFunctions k PUnit.{u + 1} K
    (by rw [IsUniformAddGroup.rightUniformSpace_eq (G := K)]; infer_instance)
    (NormedField.valuation (K := K)) fun γ => isOpen_lt continuous_nnnorm continuous_const

/-- The valuation of the one-point space of `K` is the norm of `K`. -/
theorem point_valuation_germ (c : K) :
    (point k K).valuation PUnit.unit
      ((point k K).presheaf.germ ⊤ PUnit.unit trivial fun _ => c) = ‖c‖₊ :=
  ofFunctions_valuation_germ k PUnit.{u + 1} K _ _ _ PUnit.unit ⊤ trivial _

/-- There is an object of `(V)` over `k` with a point at which the valuation of a scalar is at
most `1` exactly when its norm is, as at the point of the adic spectrum of `k` with its ring of
elements of norm at most `1`. -/
theorem exists_valuation_le_one_iff_norm_le_one :
    ∃ (X : ValuedSpaceOver.{u, 0} k) (x : X.carrier), ∀ c : k,
      X.valuation x (X.presheaf.germ ⊤ x trivial (algebraMap k (X.presheaf.obj (op ⊤)) c)) ≤ 1 ↔
        ‖c‖ ≤ 1 :=
  ⟨point k k, PUnit.unit, fun c => by
    rw [show algebraMap k ((point k k).presheaf.obj (op ⊤)) c = fun _ => c from rfl,
      point_valuation_germ]
    exact Iff.rfl⟩

/-- The continuous homomorphism of `k`-algebras `k → K`. -/
noncomputable def algebraMapContinuousAlgHom : k →A[k] K :=
  ⟨Algebra.ofId k K, continuous_algebraMap k K⟩

instance : IsLocalHom (algebraMapContinuousAlgHom k K : k →+* K) :=
  ⟨fun a ha => isUnit_iff_ne_zero.2 fun h => not_isUnit_zero (M₀ := K) <| by
    have h0 : (algebraMapContinuousAlgHom k K : k →+* K) a = 0 := h ▸ map_zero _
    exact h0 ▸ ha⟩

/-- For a complete nonarchimedean extension field `K` of `k` there is a morphism of `(V)` from
the one-point space of `K` to the one-point space of `k` whose map of global sections is the
inclusion of `k` in `K`. -/
theorem exists_hom_point_app_top :
    ∃ f : point k K ⟶ point k k, ∀ c : k,
      f.1.c.app (op ⊤) (fun _ => c) = fun _ => algebraMap k K c :=
  ⟨ofFunctionsHom id (algebraMapContinuousAlgHom k K) (Valuation.IsEquiv.of_eq <|
    Valuation.ext fun c => nnnorm_algebraMap' K c), fun _ => rfl⟩

/-- The discrete space with two points, each with ring of germs `k` and valuation `c ↦ ‖c‖`:
the disjoint union of two copies of the one-point space of `k`. -/
noncomputable def twoPoints : ValuedSpaceOver.{u, 0} k :=
  ofFunctions k (PUnit.{u + 1} ⊕ PUnit.{u + 1}) k
    (by rw [IsUniformAddGroup.rightUniformSpace_eq (G := k)]; infer_instance)
    (NormedField.valuation (K := k)) fun γ => isOpen_lt continuous_nnnorm continuous_const

/-- The inclusion of the first point in the space with two points. -/
noncomputable def pointToTwoPoints : point k k ⟶ twoPoints k :=
  ofFunctionsHom Sum.inl (algebraMapContinuousAlgHom k k) (Valuation.IsEquiv.of_eq <|
    Valuation.ext fun c => nnnorm_algebraMap' k c)

/-- There is a morphism of `(V)` whose map of sections is not injective: the inclusion of a
point in the discrete space with two points, on the functions on the two points. So the maps
of sections of a morphism need not be topological embeddings. -/
theorem exists_hom_app_not_injective :
    ∃ (X Y : ValuedSpaceOver.{u, 0} k) (f : X ⟶ Y) (V : Opens Y.carrier),
      ¬ Function.Injective (f.1.c.app (op V)) :=
  ⟨point k k, twoPoints k, pointToTwoPoints k, ⊤, fun h => by
    have h0 := h (a₁ := fun y => Sum.elim (fun _ => (0 : k)) (fun _ => (1 : k)) y.1) (a₂ := 0) rfl
    exact one_ne_zero (congrFun h0 ⟨Sum.inr PUnit.unit, trivial⟩)⟩

/-- A morphism of locally ringed spaces that is not a morphism of `(V)`: a local endomorphism
`g` of the ring `K` that moves a scalar of `k` induces an endomorphism of the locally ringed
space of the one-point space of `K`, which underlies no morphism of `(V)` over `k`. -/
theorem not_exists_hom_eq_fnHom (g : K →+* K) [IsLocalHom g] (c : k)
    (hc : g (algebraMap k K c) ≠ algebraMap k K c) :
    ¬ ∃ f : point k K ⟶ point k K, f.1 = fnHom (X := PUnit.{u + 1}) id g := by
  rintro ⟨⟨_, hf⟩, rfl⟩
  exact hc (congrFun (hf.2.1 ⊤ c) ⟨PUnit.unit, trivial⟩)

open SheafyHuberPairs in
/-- The adic spectrum of `(ℚ₂, ℤ₂)` as an object of `(V)` over `ℚ₂`: there are an object `X`, a
homeomorphism `h` of its space onto `Spa(ℚ₂, ℤ₂)` and an isomorphism `φ` of topological rings
from the global sections of the structure presheaf of `Spa(ℚ₂, ℤ₂)` onto `𝒪_X(X)`, carrying the
image of a scalar to that scalar, such that the valuation of `X` at a point `x` compares the
functions of two scalars `a`, `b` as the point `h x` of the adic spectrum, a valuation of `ℚ₂`,
compares `a` and `b`; and in the stalk at `x` the germs of valuation `0` are the non-units. -/
theorem exists_homeomorph_spa_padic :
    ∃ (X : ValuedSpaceOver.{0, 0} ℚ_[2]) (h : X.carrier ≃ₜ Spa huberPair₂)
      (φ : Spa.structureSections huberPair₂ Set.univ ≃+* X.presheaf.obj (op ⊤)),
      Continuous φ ∧ Continuous φ.symm ∧
      (∀ c : ℚ_[2], φ (Spa.toStructureSections huberPair₂ Set.univ c) =
        algebraMap ℚ_[2] (X.presheaf.obj (op ⊤)) c) ∧
      (∀ (x : X.carrier) (a b : ℚ_[2]),
        X.valuation x (X.presheaf.germ ⊤ x trivial
            (φ (Spa.toStructureSections huberPair₂ Set.univ a))) ≤
          X.valuation x (X.presheaf.germ ⊤ x trivial
            (φ (Spa.toStructureSections huberPair₂ Set.univ b))) ↔
          (h x).1.vle a b) ∧
      ∀ (x : X.carrier) (t : X.presheaf.stalk x), X.valuation x t = 0 ↔ ¬ IsUnit t := by
  have : Unique (Spa huberPair₂) := ⟨⟨padicPoint⟩, eq_padicPoint⟩
  have : Unique ((⊤ : Opens (TopCat.of PUnit.{1})) : Type) :=
    ⟨⟨⟨PUnit.unit, trivial⟩⟩, fun _ => rfl⟩
  obtain ⟨hbij, hopen⟩ := Spa.bijective_toStructureSections_univ huberPair₂
  let ψ : ℚ_[2] ≃+* Spa.structureSections huberPair₂ Set.univ :=
    RingEquiv.ofBijective (Spa.toStructureSections huberPair₂ Set.univ) hbij
  have hψ : ∀ c : ℚ_[2], ψ.symm (Spa.toStructureSections huberPair₂ Set.univ c) = c :=
    fun c => ψ.symm_apply_apply c
  let φ : Spa.structureSections huberPair₂ Set.univ ≃+*
      (point ℚ_[2] ℚ_[2]).presheaf.obj (op ⊤) :=
    ψ.symm.trans (RingEquiv.piUnique fun _ : (⊤ : Opens (TopCat.of PUnit.{1})) => ℚ_[2]).symm
  have hφ : ∀ c : ℚ_[2], φ (Spa.toStructureSections huberPair₂ Set.univ c) = fun _ => c :=
    fun c => funext fun _ => hψ c
  refine ⟨point ℚ_[2] ℚ_[2], Homeomorph.homeomorphOfUnique PUnit.{1} (Spa huberPair₂), φ,
    ?_, ?_, hφ, fun x a b => ?_, fun x t => ?_⟩
  · exact continuous_pi fun _ => (ψ.toEquiv.continuous_symm_iff).2 hopen
  · exact (Spa.continuous_toStructureSections huberPair₂ Set.univ).comp (continuous_apply _)
  · have hv : ∀ c : ℚ_[2], (point ℚ_[2] ℚ_[2]).valuation x
        ((point ℚ_[2] ℚ_[2]).presheaf.germ ⊤ x trivial
          (φ (Spa.toStructureSections huberPair₂ Set.univ c))) = ‖c‖₊ := fun c =>
      (congrArg (fun s => (point ℚ_[2] ℚ_[2]).valuation x
        ((point ℚ_[2] ℚ_[2]).presheaf.germ ⊤ x trivial s)) (hφ c)).trans
        (ofFunctions_valuation_germ ℚ_[2] PUnit.{1} ℚ_[2] _ _ _ x ⊤ trivial _)
    rw [vle_iff₂]
    exact ⟨fun h => ((hv a).symm.trans_le (h.trans_eq (hv b)) : ‖a‖₊ ≤ ‖b‖₊),
      fun h => (hv a).trans_le ((show ‖a‖₊ ≤ ‖b‖₊ from h).trans_eq (hv b).symm)⟩
  · have h0 : (point ℚ_[2] ℚ_[2]).valuation x t = 0 ↔
        stalkEquiv (X := PUnit.{1}) (K := ℚ_[2]) x t = 0 :=
      (NormedField.valuation (K := ℚ_[2])).zero_iff
    rw [h0, ← MulEquiv.isUnit_map (f := (stalkEquiv (X := PUnit.{1}) (K := ℚ_[2]) x)) (x := t),
      isUnit_iff_ne_zero, not_not]
    exact Iff.rfl

end point

section sections

variable {k : Type u} [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k]

/-- The rings of sections are complete: a ring homomorphism from a ring of sections to a Hausdorff
topological ring that is a topological embedding has closed range. -/
theorem isClosed_range_of_isEmbedding (X : ValuedSpaceOver.{u, v} k) (U : Opens X.carrier)
    {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
    (g : X.presheaf.obj (op U) →+* A) (hg : IsEmbedding g) : IsClosed (Set.range g) := by
  let : UniformSpace (X.presheaf.obj (op U)) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (X.presheaf.obj (op U)) := isUniformAddGroup_of_addCommGroup
  let : UniformSpace A := IsTopologicalAddGroup.rightUniformSpace A
  have : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  have := X.completeSpace U
  exact (AddMonoidHom.isUniformInducing_of_isInducing hg.isInducing).isComplete_range.isClosed

/-- The valuations are continuous on local sections: a section over an open set whose powers
tend to `0` has value less than `1` at every point of the open set. -/
theorem valuation_germ_lt_one_of_tendsto_pow (X : ValuedSpaceOver.{u, v} k) (U : Opens X.carrier)
    (x : X.carrier) (hx : x ∈ U) (f : X.presheaf.obj (op U))
    (hf : Filter.Tendsto (fun n : ℕ => f ^ n) Filter.atTop (𝓝 0)) :
    X.valuation x (X.presheaf.germ U x hx f) < 1 := by
  have hopen := X.isOpen_valuation_lt x U hx 1
  have h0 : (0 : X.presheaf.obj (op U)) ∈
      {g | X.valuation x (X.presheaf.germ U x hx g) < ((1 : (X.Γ₀ x)ˣ) : X.Γ₀ x)} := by
    simp
  obtain ⟨n, hn⟩ := (hf.eventually (hopen.mem_nhds h0)).exists
  by_contra h
  rw [not_lt] at h
  have h1 : (1 : X.Γ₀ x) ≤ X.valuation x (X.presheaf.germ U x hx (f ^ n)) := by
    rw [map_pow, map_pow]
    exact one_le_pow₀ h
  exact absurd hn (not_lt.2 (by simpa using h1))

/-- The restriction maps are `k`-linear: the restriction of a scalar multiple of a section is
the scalar multiple of its restriction. -/
theorem map_smul_section (X : ValuedSpaceOver.{u, v} k) {U V : Opens X.carrier} (i : U ⟶ V)
    (c : k) (f : X.presheaf.obj (op V)) :
    X.presheaf.map i.op (c • f) = c • X.presheaf.map i.op f := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, X.map_algebraMap i c]

end sections

end Test
end ValuedSpaceOver
end AlgebraicGeometry

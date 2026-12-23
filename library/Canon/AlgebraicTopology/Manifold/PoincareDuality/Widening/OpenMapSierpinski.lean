import Canon.AlgebraicTopology.Manifold.PoincareDuality
import Mathlib.Topology.Separation.Hausdorff

namespace OpenMapWidening

open CategoryTheory Limits Opposite TopologicalSpace Simplicial TopCat

/-- The normalized singular chains of the one-point space vanish outside degree `0`: every
singular simplex of positive dimension of a point is degenerate.

See more: May, A Concise Course in Algebraic Topology, §5, unnumbered, prose (p. 161).
Catalogue: ht-con-covariant-map-on-compactly-supported-cohomology-induced-by-a. -/
theorem isZero_chains_point (k : ℤ) (hk : k ≠ 0) :
    IsZero ((normalizedSingularChains ℤ (TopCat.of PUnit.{1})).X k) := by
  have : (toSSet.obj (TopCat.of PUnit.{1})).HasDimensionLT 1 :=
    { degenerate_eq_top := fun n hn => by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        refine Set.eq_univ_of_forall fun x => ?_
        have hs : Subsingleton ((toSSet.obj (TopCat.of PUnit.{1})) _⦋m + 1⦌) :=
          ⟨fun a b => (toSSetObjEquiv _ _).injective (ContinuousMap.ext fun _ => rfl)⟩
        let y := (toSSetObjEquiv (TopCat.of PUnit.{1}) (op ⦋m⦌)).symm
          (ContinuousMap.const _ PUnit.unit)
        rw [Subsingleton.elim x ((toSSet.obj (TopCat.of PUnit.{1})).σ 0 y)]
        exact (toSSet.obj (TopCat.of PUnit.{1})).σ_mem_degenerate 0 y }
  cases k with
  | ofNat n =>
    exact ((toSSet.obj (TopCat.of PUnit.{1})).isZero_normalizedChainComplex_X_of_hasDimensionLT
      (ModuleCat.of ℤ ℤ) n 1
      (Nat.one_le_iff_ne_zero.2 fun h => hk (by rw [h]; rfl))).of_iso
      (((toSSet.obj (TopCat.of PUnit.{1})).normalizedChainComplex _).extendXIso
        ComplexShape.embeddingDownNatToInt (i := n) rfl)
  | negSucc n =>
    exact HomologicalComplex.isZero_extend_X _ _ _ fun i h => by
      change Int.ofNat i = Int.negSucc n at h; cases h

/-- `H^0(pt, pt - pt; ℤ) = H^0(pt; ℤ)` is not zero: the relative chains are the chains of the
point (the subspace `pt - pt` is empty), which are `ℤ` in degree `0` and zero elsewhere, so
`H^0` is `Hom(ℤ, ℤ) ≠ 0`.

See more: May, A Concise Course in Algebraic Topology, §5, unnumbered, prose (p. 161).
Catalogue: ht-con-covariant-map-on-compactly-supported-cohomology-induced-by-a. -/
theorem not_isZero_relativeSingularCohomology_point :
    ¬ IsZero ((relativeSingularCohomologyFunctor ℤ (ModuleCat.of ℤ ℤ) 0).obj
      (op (pair (TopCat.of PUnit.{1}) (Set.univ : Set PUnit.{1})ᶜ))) := by
  intro h
  have ez : ∀ {X : ModuleCat.{0} ℤ} (_ : IsZero X) (x : X), x = 0 := fun hX x => by
    simpa only [ModuleCat.hom_id, LinearMap.id_coe, id_eq, ModuleCat.hom_zero,
      LinearMap.zero_apply] using congrArg (fun f => f.hom x) (hX.eq_of_src (𝟙 _) 0)
  have hE : IsEmpty (of ((Set.univ : Set PUnit.{1})ᶜ : Set (TopCat.of PUnit.{1}))) :=
    ⟨fun y => y.2 trivial⟩
  have : (toSSet.obj (of ((Set.univ : Set PUnit.{1})ᶜ : Set (TopCat.of PUnit.{1})))).HasDimensionLT
      0 :=
    { degenerate_eq_top := fun _ _ => Set.eq_univ_of_forall fun x =>
        isEmptyElim ((toSSetObjEquiv _ _ x) (Classical.arbitrary _)) }
  have hA : ∀ k : ℤ, IsZero ((normalizedSingularChains ℤ
      (of ((Set.univ : Set PUnit.{1})ᶜ : Set (TopCat.of PUnit.{1})))).X k) := fun k => by
    cases k with
    | ofNat n =>
      exact ((toSSet.obj _).isZero_normalizedChainComplex_X_of_hasDimensionLT
        (ModuleCat.of ℤ ℤ) n 0).of_iso (((toSSet.obj _).normalizedChainComplex _).extendXIso
          ComplexShape.embeddingDownNatToInt (i := n) rfl)
    | negSucc n =>
      exact HomologicalComplex.isZero_extend_X _ _ _ fun i h => by
        change Int.ofNat i = Int.negSucc n at h; cases h
  have hf : (normalizedSingularChainFunctor ℤ).map
      (pair (TopCat.of PUnit.{1}) (Set.univ : Set PUnit.{1})ᶜ).hom = 0 :=
    HomologicalComplex.hom_ext _ _ fun k => (hA k).eq_of_src _ _
  have := cokernel.π_of_zero hf
  let p : ∀ k : ℤ, (normalizedSingularChains ℤ (TopCat.of PUnit.{1})).X k ≅
      (relativeSingularChains ℤ (pair (TopCat.of PUnit.{1}) (Set.univ : Set PUnit.{1})ᶜ)).X k :=
    fun k => (HomologicalComplex.eval _ _ k).mapIso (asIso (cokernel.π
      ((normalizedSingularChainFunctor ℤ).map
        (pair (TopCat.of PUnit.{1}) (Set.univ : Set PUnit.{1})ᶜ).hom)))
  have hR : ∀ k : ℤ, k ≠ 0 → IsZero ((relativeSingularChains ℤ
      (pair (TopCat.of PUnit.{1}) (Set.univ : Set PUnit.{1})ᶜ)).X k) := fun k hk =>
    (isZero_chains_point k hk).of_iso (p k).symm
  have hHom : ∀ k : ℤ, k ≠ 0 → IsZero (ModuleCat.of ℤ ((relativeSingularChains ℤ
      (pair (TopCat.of PUnit.{1}) (Set.univ : Set PUnit.{1})ᶜ)).X k →ₗ[ℤ] ModuleCat.of ℤ ℤ)) :=
    fun k hk => by
      have : Subsingleton ((relativeSingularChains ℤ
          (pair (TopCat.of PUnit.{1}) (Set.univ : Set PUnit.{1})ᶜ)).X k →ₗ[ℤ] ModuleCat.of ℤ ℤ) :=
        ⟨fun f g => LinearMap.ext fun x => by rw [ez (hR k hk) x, map_zero, map_zero]⟩
      exact ModuleCat.isZero_of_subsingleton _
  let C := (homCochainFunctor ℤ (ModuleCat.of ℤ ℤ)).obj
    (op (relativeSingularChains ℤ (pair (TopCat.of PUnit.{1}) (Set.univ : Set PUnit.{1})ᶜ)))
  have h1 : IsZero (C.homology ((0 : ℕ) : ℤ)) := h
  have hC1 : IsZero (C.X 1) := hHom 1 one_ne_zero
  have hCm : IsZero (C.X (-1)) := hHom (-1) (by decide)
  have h2 : IsZero (C.X ((0 : ℕ) : ℤ)) :=
    ((h1.of_iso (C.isoHomologyπ (-1) _ (by simp only [CharP.cast_eq_zero,
      CochainComplex.prev, zero_sub]) (hCm.eq_of_src _ _))).of_iso
      (C.iCyclesIso _ 1 (by simp only [CharP.cast_eq_zero, CochainComplex.next, zero_add])
        (hC1.eq_of_tgt _ _)).symm)
  have : Unique ((toSSet.obj (TopCat.of PUnit.{1})).nonDegenerate 0) :=
    { default := ⟨(toSSetObjEquiv (TopCat.of PUnit.{1}) (op ⦋0⦌)).symm
        (ContinuousMap.const _ PUnit.unit), by rw [SSet.nondegenerate_zero]; trivial⟩
      uniq := fun a => Subtype.ext ((toSSetObjEquiv _ _).injective
        (ContinuousMap.ext fun _ => rfl)) }
  let e0 : (normalizedSingularChains ℤ (TopCat.of PUnit.{1})).X ((0 : ℕ) : ℤ) ≅
      ModuleCat.of ℤ ℤ :=
    ((toSSet.obj (TopCat.of PUnit.{1})).normalizedChainComplex _).extendXIso
      ComplexShape.embeddingDownNatToInt (i := 0) rfl ≪≫
    IsColimit.coconePointUniqueUpToIso
      (s := (toSSet.obj (TopCat.of PUnit.{1})).cofanNormalizedChainComplex (ModuleCat.of ℤ ℤ) 0)
      ((toSSet.obj (TopCat.of PUnit.{1})).isColimitCofanNormalizedChainComplex
        (ModuleCat.of ℤ ℤ) 0)
      (colimit.isColimit _) ≪≫
    coproductUniqueIso fun (_ : (toSSet.obj (TopCat.of PUnit.{1})).nonDegenerate 0) =>
      ModuleCat.of ℤ ℤ
  let φ : (relativeSingularChains ℤ (pair (TopCat.of PUnit.{1})
      (Set.univ : Set PUnit.{1})ᶜ)).X ((0 : ℕ) : ℤ) →ₗ[ℤ] ModuleCat.of ℤ ℤ :=
    e0.hom.hom ∘ₗ (p ((0 : ℕ) : ℤ)).inv.hom
  have a1 : (p ((0 : ℕ) : ℤ)).inv.hom ((p ((0 : ℕ) : ℤ)).hom.hom (e0.inv.hom 1)) =
      e0.inv.hom 1 := by
    rw [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
  have a2 : e0.hom.hom (e0.inv.hom 1) = 1 := by
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  have hφ : φ ((p ((0 : ℕ) : ℤ)).hom.hom (e0.inv.hom 1)) = 1 := by
    change e0.hom.hom ((p ((0 : ℕ) : ℤ)).inv.hom ((p ((0 : ℕ) : ℤ)).hom.hom (e0.inv.hom 1))) = 1
    rw [a1, a2]
  have h0 : φ = 0 := ez h2 φ
  rw [h0, LinearMap.zero_apply] at hφ
  exact zero_ne_one hφ

/-- `H_c^0(Prop; ℤ) ≠ 0` for Sierpiński space `Prop`: it is finite, hence compact, so the term
at `K = Prop` maps isomorphically onto the colimit, and the constant maps `pt → Prop → pt`
compose to the identity, so `H^0(pt; ℤ) ≠ 0` is a retract of that term.

See more: May, A Concise Course in Algebraic Topology, §5, unnumbered, prose (p. 161).
Catalogue: ht-con-covariant-map-on-compactly-supported-cohomology-induced-by-a. -/
theorem not_isZero_compactlySupportedSingularCohomology_sierpinski :
    ¬ IsZero (compactlySupportedSingularCohomology ℤ (TopCat.of Prop) (ModuleCat.of ℤ ℤ) 0) := by
  intro h
  let f : TopCat.of Prop ⟶ TopCat.of PUnit.{1} := ofHom (ContinuousMap.const Prop PUnit.unit)
  let s : TopCat.of PUnit.{1} ⟶ TopCat.of Prop := ofHom (ContinuousMap.const PUnit.{1} True)
  have hcomp : preimagePairMap s (f ⁻¹' (Set.univ : Set PUnit.{1})) ≫
      preimagePairMap f (Set.univ : Set PUnit.{1}) =
      𝟙 (pair (TopCat.of PUnit.{1}) (Set.univ : Set PUnit.{1})ᶜ) :=
    Arrow.hom_ext _ _ (by ext; rfl) (by ext; rfl)
  have hid := congrArg
    (fun g => (relativeSingularCohomologyFunctor ℤ (ModuleCat.of ℤ ℤ) 0).map g.op) hcomp
  dsimp only at hid
  rw [op_comp, Functor.map_comp] at hid
  have hid' := hid.trans ((relativeSingularCohomologyFunctor ℤ (ModuleCat.of ℤ ℤ) 0).map_id _)
  let K : Compacts (TopCat.of Prop) :=
    ⟨f ⁻¹' (Set.univ : Set PUnit.{1}), (Set.toFinite _).isCompact⟩
  have hT : IsTerminal K :=
    IsTerminal.ofUniqueHom (fun _ => homOfLE fun x _ => Set.mem_univ (f x))
      fun _ _ => Subsingleton.elim _ _
  have hZ : IsZero ((relativeSingularCohomologyFunctor ℤ (ModuleCat.of ℤ ℤ) 0).obj
      (op (pair (TopCat.of Prop) (f ⁻¹' (Set.univ : Set PUnit.{1}))ᶜ))) :=
    h.of_iso (@asIso _ _ _ _ _ (IsColimit.isIso_ι_app_of_isTerminal (colimit.isColimit
      (compactComplementPairs (TopCat.of Prop) ⋙
        relativeSingularCohomologyFunctor ℤ (ModuleCat.of ℤ ℤ) 0)) K hT))
  refine not_isZero_relativeSingularCohomology_point ((IsZero.iff_id_eq_zero _).2 ?_)
  rw [← hid', hZ.eq_of_tgt ((relativeSingularCohomologyFunctor ℤ (ModuleCat.of ℤ ℤ) 0).map
    (preimagePairMap f (Set.univ : Set PUnit.{1})).op) 0, zero_comp]

/-- For `U = M` the hypothesis of the declaration holds in every space `M` (here with coefficients
`ℤ` in degree `0`): each excision map
`(M, M - K) → (M, M - K)` of pairs is a homeomorphism of pairs, so `excisionTrans` is an
isomorphism.

See more: May, A Concise Course in Algebraic Topology, §5, unnumbered, prose (p. 161).
Catalogue: ht-con-covariant-map-on-compactly-supported-cohomology-induced-by-a. -/
theorem isIso_excisionTrans_top (M : TopCat.{0}) :
    IsIso (excisionTrans ℤ (⊤ : Opens M) (ModuleCat.of ℤ ℤ) 0) :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun K =>
    have : IsIso (excisionPairMap (⊤ : Opens M) K).left :=
      ⟨⟨ofHom ⟨fun x => ⟨⟨x.1, True.intro⟩, fun hx => x.2 ⟨_, hx, rfl⟩⟩,
        ((continuous_subtype_val.subtype_mk _).subtype_mk _)⟩, by ext; rfl, by ext; rfl⟩⟩
    have : IsIso (excisionPairMap (⊤ : Opens M) K).right :=
      ⟨⟨ofHom ⟨fun x => ⟨x, True.intro⟩, continuous_id.subtype_mk _⟩, by ext; rfl,
        by ext; rfl⟩⟩
    have : IsIso (excisionPairMap (⊤ : Opens M) K) :=
      Arrow.isIso_of_isIso_left_of_isIso_right _
    Functor.map_isIso (relativeSingularCohomologyFunctor ℤ (ModuleCat.of ℤ ℤ) 0)
      (excisionPairMap (⊤ : Opens M) K).op

/-- For a finite space `M` with `H_c^0(M; ℤ) ≠ 0`, the covariant map `H_c^0(M; ℤ) → H_c^0(M; ℤ)`
of `U = M` is not zero: at `K = M` it undoes excision, so it carries the term at `K` to the
canonical map into `H_c^0(M; ℤ)`, an isomorphism as `K = M` is the largest compact set.

See more: May, A Concise Course in Algebraic Topology, §5, unnumbered, prose (p. 161).
Catalogue: ht-con-covariant-map-on-compactly-supported-cohomology-induced-by-a. -/
theorem compactlySupportedCohomologyOpenMap_top_ne_zero (M : TopCat.{0}) [Finite M]
    (hM : ¬ IsZero (compactlySupportedSingularCohomology ℤ M (ModuleCat.of ℤ ℤ) 0)) :
    @compactlySupportedCohomologyOpenMap ℤ _ M ⊤ (ModuleCat.of ℤ ℤ) 0
      (isIso_excisionTrans_top M) ≠ 0 := by
  intro h0
  have : IsIso (excisionTrans ℤ (⊤ : Opens M) (ModuleCat.of ℤ ℤ) 0) := isIso_excisionTrans_top M
  let K : Compacts (of ↥(⊤ : Opens M)) := ⟨Set.univ, (Set.toFinite _).isCompact⟩
  have e : (excisionTrans ℤ (⊤ : Opens M) (ModuleCat.of ℤ ℤ) 0).app K ≫ colimit.ι _ K ≫
      @compactlySupportedCohomologyOpenMap ℤ _ M ⊤ (ModuleCat.of ℤ ℤ) 0
        (isIso_excisionTrans_top M) =
      colimit.ι (compactComplementPairs M ⋙
        relativeSingularCohomologyFunctor ℤ (ModuleCat.of ℤ ℤ) 0)
        (K.map _ continuous_subtype_val) := by
    simp only [Functor.comp_obj, compactlySupportedCohomologyOpenMap, ι_colimMap_assoc,
      NatIso.isIso_inv_app, colimit.ι_pre, IsIso.hom_inv_id_assoc]
    rfl
  rw [h0, comp_zero, comp_zero] at e
  have hT : IsTerminal (K.map _ continuous_subtype_val) :=
    IsTerminal.ofUniqueHom
      (fun _ => homOfLE fun x _ => ⟨⟨x, trivial⟩, Set.mem_univ _, rfl⟩)
      fun _ _ => Subsingleton.elim _ _
  have hI : IsIso (colimit.ι (compactComplementPairs M ⋙
      relativeSingularCohomologyFunctor ℤ (ModuleCat.of ℤ ℤ) 0)
      (K.map _ continuous_subtype_val)) :=
    IsColimit.isIso_ι_app_of_isTerminal (colimit.isColimit _) _ hT
  refine hM ((IsZero.iff_id_eq_zero _).2 ?_)
  change 𝟙 (colimit (compactComplementPairs M ⋙
    relativeSingularCohomologyFunctor ℤ (ModuleCat.of ℤ ℤ) 0)) = 0
  exact (IsIso.inv_hom_id _).symm.trans
    ((congrArg (inv (colimit.ι (compactComplementPairs M ⋙
      relativeSingularCohomologyFunctor ℤ (ModuleCat.of ℤ ℤ) 0)
      (K.map _ continuous_subtype_val)) ≫ ·) e.symm).trans comp_zero)

/-- Sierpiński space `Prop` is not Hausdorff: every neighbourhood of `False` is the whole space,
so it meets every neighbourhood of `True`. A manifold is Hausdorff, so `Prop` is no manifold and
May's standing hypothesis on `M` fails of it.
See more: May, A Concise Course in Algebraic Topology, §5, unnumbered, prose (p. 161).
Catalogue: ht-con-covariant-map-on-compactly-supported-cohomology-induced-by-a. -/
theorem not_t2Space_sierpinski : ¬ T2Space Prop := by
  intro h
  have hd : Disjoint (nhds True) (nhds False) :=
    t2Space_iff_disjoint_nhds.1 h (show True ≠ False from fun e => cast e trivial)
  rw [nhds_false, disjoint_top] at hd
  exact (nhds_neBot (x := True)).ne hd

/-- The declaration takes Sierpiński space `M = Prop` (not Hausdorff, so excluded by May's
hypothesis) with `U = M`, where its excision hypothesis holds, and its value there,
`H_c^0(Prop; ℤ) → H_c^0(Prop; ℤ)`, is not zero. The zero map fails this.
See more: May, A Concise Course in Algebraic Topology, §5, unnumbered, prose (p. 161).
Catalogue: ht-con-covariant-map-on-compactly-supported-cohomology-induced-by-a. -/
theorem compactlySupportedCohomologyOpenMap_sierpinski_ne_zero :
    ¬ T2Space Prop ∧
      @compactlySupportedCohomologyOpenMap ℤ _ (TopCat.of Prop) ⊤ (ModuleCat.of ℤ ℤ) 0
        (isIso_excisionTrans_top (TopCat.of Prop)) ≠ 0 :=
  ⟨not_t2Space_sierpinski, compactlySupportedCohomologyOpenMap_top_ne_zero (TopCat.of Prop)
    not_isZero_compactlySupportedSingularCohomology_sierpinski⟩

/-- The printed case given back: for the one-point space, a closed `0`-manifold (Hausdorff), and
`U` the whole space, the covariant map `H_c^0(pt; ℤ) → H_c^0(pt; ℤ)` is not zero.
See more: May, A Concise Course in Algebraic Topology, §5, unnumbered, prose (p. 161).
Catalogue: ht-con-covariant-map-on-compactly-supported-cohomology-induced-by-a. -/
theorem compactlySupportedCohomologyOpenMap_point_ne_zero :
    T2Space PUnit.{1} ∧
      @compactlySupportedCohomologyOpenMap ℤ _ (TopCat.of PUnit.{1}) ⊤ (ModuleCat.of ℤ ℤ) 0
        (isIso_excisionTrans_top (TopCat.of PUnit.{1})) ≠ 0 :=
  ⟨inferInstance, compactlySupportedCohomologyOpenMap_top_ne_zero (TopCat.of PUnit.{1})
    fun h => not_isZero_relativeSingularCohomology_point
      (h.of_iso (@asIso _ _ _ _ _ (IsColimit.isIso_ι_app_of_isTerminal (colimit.isColimit
        (compactComplementPairs (TopCat.of PUnit.{1}) ⋙
          relativeSingularCohomologyFunctor ℤ (ModuleCat.of ℤ ℤ) 0)) ⊤ isTerminalTop)))⟩

end OpenMapWidening

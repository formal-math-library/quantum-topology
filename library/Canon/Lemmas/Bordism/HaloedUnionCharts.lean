import Canon.Lemmas.Bordism.HaloedUnion
import Canon.Lemmas.Manifold.CornerInverse

/-!
# Disjoint unions of haloed bordisms do not depend on charts

## Main results

* `Bordism.IsSmoothClosedEmbedding.isLocalDiffeomorph`: a smooth closed embedding onto an open part
  of a manifold of the same dimension is a local diffeomorphism, whatever the local models.
* `AdditionalLemmas.exists_hom_comp`: maps of halos over local diffeomorphisms compose.
* `HaloedBordism.IsDisjointUnionAlong.of_iso`, `TwoBordism.IsDisjointUnionAlong.of_isomorphic`:
  isomorphic bordisms have the same disjoint unions.
-/

open CategoryTheory Set Topology Manifold Module TopologicalSpace SmoothManifoldCat
open scoped ContDiff

noncomputable section

/-- A smooth closed embedding onto an open part of a manifold of the same dimension is a local
diffeomorphism, whatever the local models. -/
theorem Bordism.IsSmoothClosedEmbedding.isLocalDiffeomorph {X Y : SmoothManifoldCat}
    {f : X.M → Y.M} (hf : Bordism.IsSmoothClosedEmbedding X.I Y.I f)
    (hd : finrank ℝ X.E = finrank ℝ Y.E) (ho : IsOpen (range f)) :
    IsLocalDiffeomorph X.I Y.I ∞ f := by
  let U : Opens Y.M := ⟨range f, ho⟩
  let e : X.M ≃ₜ U := hf.2.1.isEmbedding.toHomeomorph
  have he : ContMDiff X.I Y.I ∞ e :=
    (ContMDiff.subtypeVal_comp_iff (I := X.I) (I' := Y.I) _ _).mp hf.1
  have hi x : Function.Injective (mfderiv X.I Y.I e x) := by
    have h := mfderiv_comp x ((Manifold.isLocalDiffeomorph_subtype_val (I := Y.I) (n := ∞) U
      (e x)).mdifferentiableAt (by simp)) (he.mdifferentiableAt (x := x) (by simp))
    have h' : mfderiv X.I Y.I f x = _ := h
    have h'' := hf.2.2 x
    rw [h'] at h''
    exact Function.Injective.of_comp h''
  have hb x : Function.Bijective (mfderiv X.I Y.I e x) :=
    ⟨hi x, ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (mfderiv X.I Y.I e x :
      X.E →L[ℝ] Y.E).toLinearMap) hd).1 (hi x))⟩
  let d : Diffeomorph X.I Y.I X.M U ∞ :=
    { toEquiv := e.toEquiv
      contMDiff_toFun := he
      contMDiff_invFun := contMDiff_homeomorph_symm_of_bijective_mfderiv e he hb }
  exact fun x => (d.isLocalDiffeomorph x).comp Y.I Y.M (Manifold.isLocalDiffeomorph_subtype_val U _)

namespace AdditionalLemmas

variable {n : ℕ}

/-- The partial maps of a map of halos commute with the inclusions of the smaller halations. -/
theorem eventually_incl_comm {X Y : SmoothManifoldCat} {hX : X.HaloPair n} {hY : Y.HaloPair n}
    {φ : X.M → Y.M} (H : hX.Hom hY φ) (x : X.M) : ∀ᶠ y in 𝓝 (hX.low.emb.toFun x),
      germMap H.top (germMap hX.incl (some y)) = germMap hY.incl (germMap H.low (some y)) := by
  filter_upwards [eventually_mem_nbhd hX.incl.nbhd x, eventually_mem_nbhd H.low.nbhd x,
    eventually_toEmb hX.incl (eventually_mem_nbhd H.top.nbhd x),
    eventually_toEmb H.low (eventually_mem_nbhd hY.incl.nbhd (φ x))] with y h₁ h₂ h₃ h₄
  rw [germMap_some _ h₁, germMap_some _ h₂, germMap_some _ (h₃ h₁), germMap_some _ (h₄ h₂),
    H.incl_comm y h₁ (h₃ h₁) h₂ (h₄ h₂)]

/-- Maps of halos over local diffeomorphisms compose, over an injective composite. -/
theorem exists_hom_comp {X Y Z : SmoothManifoldCat} [CompactSpace X.M] {hX : X.HaloPair n}
    {hY : Y.HaloPair n} {hZ : Z.HaloPair n} {φ : X.M → Y.M} {ψ : Y.M → Z.M}
    (hφ : IsLocalDiffeomorph X.I Y.I ∞ φ) (hψ : IsLocalDiffeomorph Y.I Z.I ∞ ψ)
    (hi : Function.Injective (ψ ∘ φ)) {H : hX.Hom hY φ} {K : hY.Hom hZ ψ}
    (hH : H.PreservesCoorientation) (hK : K.PreservesCoorientation) :
    ∃ L : hX.Hom hZ (ψ ∘ φ), L.PreservesCoorientation ∧
      (∀ x, ∀ᶠ y in 𝓝 (hX.low.emb.toFun x),
        germMap K.low (germMap H.low (some y)) = germMap L.low (some y)) ∧
      ∀ x, ∀ᶠ y in 𝓝 (hX.top.emb.toFun x),
        germMap K.top (germMap H.top (some y)) = germMap L.top (some y) := by
  have h₁ x : IsHaloMapAt hX.low hY.low (germMap H.low) x (φ x) := isHaloMapAt_germMap H.low
    (carriesNormal_of_preservesCoorientation ⟨φ, hφ.contMDiff⟩ hH.1 (hφ x))
  have h₂ x : IsHaloMapAt hX.top hY.top (germMap H.top) x (φ x) := isHaloMapAt_germMap H.top
    (carriesNormal_of_preservesCoorientation ⟨φ, hφ.contMDiff⟩ hH.2 (hφ x))
  have k₁ y : IsHaloMapAt hY.low hZ.low (germMap K.low) y (ψ y) := isHaloMapAt_germMap K.low
    (carriesNormal_of_preservesCoorientation ⟨ψ, hψ.contMDiff⟩ hK.1 (hψ y))
  have k₂ y : IsHaloMapAt hY.top hZ.top (germMap K.top) y (ψ y) := isHaloMapAt_germMap K.top
    (carriesNormal_of_preservesCoorientation ⟨ψ, hψ.contMDiff⟩ hK.2 (hψ y))
  have c₁ x := (h₁ x).comp (k₁ (φ x))
  have c₂ x := (h₂ x).comp (k₂ (φ x))
  have hc x : ∀ᶠ y in 𝓝 (hX.low.emb.toFun x),
      germMap K.top (germMap H.top (germMap hX.incl (some y))) =
        germMap hZ.incl (germMap K.low (germMap H.low (some y))) := by
    filter_upwards [eventually_incl_comm H x, (h₁ x).eventually (eventually_incl_comm K (φ x))]
      with y hy ⟨z, hz, hz'⟩
    rw [hy, hz, hz']
  obtain ⟨l, hl⟩ := exists_germ c₁ hi hc
  obtain ⟨t, ht⟩ := exists_germ c₂ hi (P := fun _ => True) fun _ => .of_forall fun _ => trivial
  have hl' x : ∀ᶠ y in 𝓝 (hX.low.emb.toFun x),
      (germMap K.low ∘ germMap H.low) (some y) = germMap l (some y) :=
    (eventually_mem_nbhd _ x).mono fun y hy => (hl y hy).1.trans (germMap_some l hy).symm
  have ht' x : ∀ᶠ y in 𝓝 (hX.top.emb.toFun x),
      (germMap K.top ∘ germMap H.top) (some y) = germMap t (some y) :=
    (eventually_mem_nbhd _ x).mono fun y hy => (ht y hy).1.trans (germMap_some t hy).symm
  refine ⟨⟨l, t, fun y m₁ m₂ m₃ m₄ => ?_⟩, ⟨preservesCoorientation_of_carriesNormal fun x =>
    carriesNormal_germ (c₁ x) (hl' x), preservesCoorientation_of_carriesNormal
    fun x => carriesNormal_germ (c₂ x) (ht' x)⟩, hl', ht'⟩
  have h := (hl y m₃).2
  have h₃ : germMap K.low (germMap H.low (some y)) = some (l.toEmb.toFun ⟨y, m₃⟩) := (hl y m₃).1
  have h₄ : germMap K.top (germMap H.top (some (hX.incl.toEmb.toFun ⟨y, m₁⟩))) =
    some (t.toEmb.toFun ⟨_, m₂⟩) := (ht _ m₂).1
  rw [germMap_some _ m₁, h₄, h₃, germMap_some _ m₄] at h
  exact Option.some_inj.1 h

/-- Germs of halations over local diffeomorphisms compose, over an injective composite. -/
theorem exists_germ_comp {X Y Z : SmoothManifoldCat} [CompactSpace X.M] {k : ℕ}
    {hX : X.CoorientedHalation k} {hY : Y.CoorientedHalation k} {hZ : Z.CoorientedHalation k}
    {φ : X.M → Y.M} {ψ : Y.M → Z.M} (hφ : IsLocalDiffeomorph X.I Y.I ∞ φ)
    (hψ : IsLocalDiffeomorph Y.I Z.I ∞ ψ) (hi : Function.Injective (ψ ∘ φ))
    {H : hX.Germ hY.Y (hY.emb.toFun ∘ φ)} {K : hY.Germ hZ.Y (hZ.emb.toFun ∘ ψ)}
    (hH : H.PreservesCoorientation) (hK : K.PreservesCoorientation) :
    ∃ L : hX.Germ hZ.Y (hZ.emb.toFun ∘ ψ ∘ φ), L.PreservesCoorientation := by
  have h x : IsHaloMapAt hX hY (germMap H) x (φ x) := isHaloMapAt_germMap H
    (carriesNormal_of_preservesCoorientation ⟨φ, hφ.contMDiff⟩ hH (hφ x))
  have k y : IsHaloMapAt hY hZ (germMap K) y (ψ y) := isHaloMapAt_germMap K
    (carriesNormal_of_preservesCoorientation ⟨ψ, hψ.contMDiff⟩ hK (hψ y))
  have c x := (h x).comp (k (φ x))
  obtain ⟨L, hL⟩ := exists_germ c hi (P := fun _ => True) fun _ => .of_forall fun _ => trivial
  exact ⟨L, preservesCoorientation_of_carriesNormal fun x => carriesNormal_germ (c x)
    ((eventually_mem_nbhd _ x).mono fun y hy => (hL y hy).1.trans (germMap_some L hy).symm)⟩

/-- A map `L` that is the composite `K ∘ H` restricts along `E` to what `K` restricts to along
`H ∘ E`. -/
theorem commutes_of_comp {W X Y Z B : SmoothManifoldCat} {hW : W.HaloPair n} {hX : X.HaloPair n}
    {hY : Y.HaloPair n} {hZ : Z.HaloPair n} {hB : B.HaloPair n} {ι : W.M → X.M} {ι' : W.M → Y.M}
    {φ : X.M → Y.M} {ψ : Y.M → Z.M} {i : W.M → B.M} {f : B.M → Z.M} {E : hW.Hom hX ι}
    {H : hX.Hom hY φ} {E' : hW.Hom hY ι'} {K : hY.Hom hZ ψ} {L : hX.Hom hZ (ψ ∘ φ)}
    {a : hW.Hom hB i} {F : hB.Hom hZ f} (hE : E.IsComp H E') (hc : E'.Commutes K a F)
    (hl : ∀ x, ∀ᶠ y in 𝓝 (hX.low.emb.toFun x),
      germMap K.low (germMap H.low (some y)) = germMap L.low (some y))
    (ht : ∀ x, ∀ᶠ y in 𝓝 (hX.top.emb.toFun x),
      germMap K.top (germMap H.top (some y)) = germMap L.top (some y)) : E.Commutes L a F := by
  refine ⟨?_, germChainEq_of_eventually fun x => ?_, germChainEq_of_eventually fun x => ?_⟩
  · rw [← hc.1, Function.comp_assoc, hE.1]
    rfl
  · filter_upwards [eventually_of_germChainEq hE.2.1 x, eventually_of_germChainEq hc.2.1 x,
      eventually_mem_nbhd E.low.nbhd x, eventually_toEmb E.low (hl (ι x)),
      eventually_mem_nbhd (interiorNbhd hW.low.emb) x] with y h₁ h₂ h₃ h₄ h₅
    have h₆ : germMap (HaloPair.Hom.refl hW).low (some y) = some y :=
      germMap_some (CoorientedHalation.Germ.refl hW.low) h₅
    rw [germMap_some E.low h₃] at h₁ ⊢
    rw [← h₄ h₃, h₁, h₆, h₂]
  · filter_upwards [eventually_of_germChainEq hE.2.2 x, eventually_of_germChainEq hc.2.2 x,
      eventually_mem_nbhd E.top.nbhd x, eventually_toEmb E.top (ht (ι x)),
      eventually_mem_nbhd (interiorNbhd hW.top.emb) x] with y h₁ h₂ h₃ h₄ h₅
    have h₆ : germMap (HaloPair.Hom.refl hW).top (some y) = some y :=
      germMap_some (CoorientedHalation.Germ.refl hW.top) h₅
    rw [germMap_some E.top h₃] at h₁ ⊢
    rw [← h₄ h₃, h₁, h₆, h₂]

end AdditionalLemmas

namespace HaloedBordism

open AdditionalLemmas

variable {n : ℕ} {A B A' B' A'' B'' : HaloedObject n}

/-- The inclusions of the pieces of a disjoint union are local diffeomorphisms. -/
theorem IsDisjointUnionAlong.isLocalDiffeomorph {V : HaloedBordism A B} {V' : HaloedBordism A' B'}
    {V'' : HaloedBordism A'' B''} {i : A.X.M → A''.X.M} {i' : A'.X.M → A''.X.M}
    {j : B.X.M → B''.X.M} {j' : B'.X.M → B''.X.M} {a : A.halo.Hom A''.halo i}
    {a' : A'.halo.Hom A''.halo i'} {b : B.halo.Hom B''.halo j} {b' : B'.halo.Hom B''.halo j'}
    {k : V.W.M → V''.W.M} {k' : V'.W.M → V''.W.M} {K : V.halo.Hom V''.halo k}
    {K' : V'.halo.Hom V''.halo k'} (h : V.IsDisjointUnionAlong V' V'' a a' b b' K K') :
    IsLocalDiffeomorph V.W.I V''.W.I ∞ k ∧ IsLocalDiffeomorph V'.W.I V''.W.I ∞ k' := by
  obtain ⟨hk, hk', hc, -⟩ := h
  refine ⟨hk.isLocalDiffeomorph (V.finrank_eq.trans V''.finrank_eq.symm) ?_,
    hk'.isLocalDiffeomorph (V'.finrank_eq.trans V''.finrank_eq.symm) ?_⟩
  · rw [← hc.symm.compl_eq]
    exact hk'.2.1.isClosed_range.isOpen_compl
  · rw [← hc.compl_eq]
    exact hk.2.1.isClosed_range.isOpen_compl

/-- A bordism isomorphic to `V` has the same disjoint unions with `V'` as `V` has: the local models
in which the two are described do not matter. -/
theorem IsDisjointUnionAlong.of_iso {V V₁ : HaloedBordism A B} {V' : HaloedBordism A' B'}
    {V'' : HaloedBordism A'' B''} {i : A.X.M → A''.X.M} {i' : A'.X.M → A''.X.M}
    {j : B.X.M → B''.X.M} {j' : B'.X.M → B''.X.M} {a : A.halo.Hom A''.halo i}
    {a' : A'.halo.Hom A''.halo i'} {b : B.halo.Hom B''.halo j} {b' : B'.halo.Hom B''.halo j'}
    {k : V.W.M → V''.W.M} {k' : V'.W.M → V''.W.M} {K : V.halo.Hom V''.halo k}
    {K' : V'.halo.Hom V''.halo k'} (h : V.IsDisjointUnionAlong V' V'' a a' b b' K K')
    (φ : Diffeomorph V₁.W.I V.W.I V₁.W.M V.W.M ∞) {H : V₁.halo.Hom V.halo φ}
    (hH : H.PreservesCoorientation) (hi : V₁.idIn.IsComp H V.idIn)
    (ho : V₁.idOut.IsComp H V.idOut) : ∃ K₁ : V₁.halo.Hom V''.halo (k ∘ φ),
      V₁.IsDisjointUnionAlong V' V'' a a' b b' K₁ K' := by
  have := V₁.compactSpace
  have hl := h.isLocalDiffeomorph.1
  obtain ⟨hk, hk', hc, hK, hK', e₁, e₂, e₃, e₄⟩ := h
  obtain ⟨L, hL, l, t⟩ := exists_hom_comp φ.isLocalDiffeomorph hl
    (hk.2.1.injective.comp φ.injective) hH hK
  refine ⟨L, ⟨hk.1.comp φ.contMDiff, hk.2.1.comp φ.toHomeomorph.isClosedEmbedding, fun x => ?_⟩,
    hk', ?_, hL, hK', commutes_of_comp hi e₁ l t, e₂, commutes_of_comp ho e₃ l t, e₄⟩
  · rw [mfderiv_comp x ((hl _).mdifferentiableAt (by simp))
      (φ.contMDiff.mdifferentiableAt (by simp))]
    exact (hk.2.2 _).comp ((φ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
      (by simp)).injective
  · exact (φ.surjective.range_comp k : range (k ∘ φ) = range k).symm ▸ hc

/-- A 2-bordism isomorphic to `α` relative to the boundary has the same disjoint unions with `β` as
`α` has. -/
theorem TwoBordism.IsDisjointUnionAlong.of_isomorphic {V : HaloedBordism A B}
    {W : HaloedBordism A' B'} {A₁ B₁ A₁' B₁' A₂ B₂ A₂' B₂' : HaloedObject n}
    {V₁ : HaloedBordism A₁ B₁} {W₁ : HaloedBordism A₁' B₁'} {V₂ : HaloedBordism A₂ B₂}
    {W₂ : HaloedBordism A₂' B₂'} {hA : A.HaloDiffeo A'} {hB : B.HaloDiffeo B'}
    {hA₁ : A₁.HaloDiffeo A₁'} {hB₁ : B₁.HaloDiffeo B₁'} {hA₂ : A₂.HaloDiffeo A₂'}
    {hB₂ : B₂.HaloDiffeo B₂'} {α α' : V.TwoBordism W hA hB} {β : V₁.TwoBordism W₁ hA₁ hB₁}
    {T : V₂.TwoBordism W₂ hA₂ hB₂} {k : V.W.M → V₂.W.M} {k' : V₁.W.M → V₂.W.M}
    {l : W.W.M → W₂.W.M} {l' : W₁.W.M → W₂.W.M} {i : A.X.M → A₂.X.M} {i' : A₁.X.M → A₂.X.M}
    {j : B.X.M → B₂.X.M} {j' : B₁.X.M → B₂.X.M}
    (h : α.IsDisjointUnionAlong β T k k' l l' i i' j j') (e : α'.Isomorphic α) :
    α'.IsDisjointUnionAlong β T k k' l l' i i' j j' := by
  have := α'.compactSpace
  obtain ⟨φ, χ, hχ, eV, eW, eA, eB⟩ := e
  obtain ⟨m, m', hm, hm', hc, V, V', W, W', fA, fA', fB, fB', ⟨κ, hκ⟩, hκ'⟩ := h
  have hl : IsLocalDiffeomorph α.S.I T.S.I ∞ m := by
    refine hm.isLocalDiffeomorph (α.finrank_eq.trans T.finrank_eq.symm) ?_
    rw [← hc.symm.compl_eq]
    exact hm'.2.1.isClosed_range.isOpen_compl
  refine ⟨m ∘ φ, m', ⟨hm.1.comp φ.contMDiff, hm.2.1.comp φ.toHomeomorph.isClosedEmbedding,
    fun x => ?_⟩, hm', (φ.surjective.range_comp m : range (m ∘ φ) = range m).symm ▸ hc, ?_, V', ?_,
    W', fun a t => ?_, fA', fun b t => ?_, fB', exists_germ_comp φ.isLocalDiffeomorph hl
      (hm.2.1.injective.comp φ.injective) hχ hκ, hκ'⟩
  · rw [mfderiv_comp x ((hl _).mdifferentiableAt (by simp))
      (φ.contMDiff.mdifferentiableAt (by simp))]
    exact (hm.2.2 _).comp ((φ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
      (by simp)).injective
  · rw [Function.comp_assoc, eV, V]
  · rw [Function.comp_assoc, eW, W]
  · exact (congrArg m (congrFun eA (a, t))).trans (fA a t)
  · exact (congrArg m (congrFun eB (b, t))).trans (fB b t)

end HaloedBordism

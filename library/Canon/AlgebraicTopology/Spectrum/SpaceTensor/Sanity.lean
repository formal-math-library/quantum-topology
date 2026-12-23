import Canon.AlgebraicTopology.Spectrum.SpaceTensor
import Canon.Lemmas.Spectrum.CofreeIndiscreteSpectrum

/-!
# Tests for the tensor and the cotensor of a spectrum by an unpointed space
-/

namespace CoordinateFree.SpaceTensorSanity

noncomputable section

universe u v w

open CategoryTheory OnePoint Topology

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- A function on `(K ⊕ 1) × Z` that is constant on the added point and continuous on the compact
Hausdorff spaces over `K × Z` is continuous on those over `(K ⊕ 1) × Z`. -/
theorem continuous_sumElim_test {K Z Y : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    [TopologicalSpace Y] (g : K → Z → Y)
    (hg : ∀ (T : CompHaus.{u}) (a : C(T, K × Z)), Continuous fun t => g (a t).1 (a t).2)
    (y : Y) (T : CompHaus.{u}) (a : C(T, (K ⊕ PUnit.{u + 1}) × Z)) :
    Continuous fun t => Sum.elim (fun k => g k (a t).2) (fun _ => y) (a t).1 := by
  let S : Set T := (fun t => (a t).1) ⁻¹' Set.range Sum.inl
  have hS : IsClopen S := IsClopen.preimage ⟨isClosed_range_inl, isOpen_range_inl⟩
    (continuous_fst.comp a.continuous)
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.1.isCompact
  let k : S → K := fun t =>
    (IsEmbedding.inl (X := K) (Y := PUnit.{u + 1})).toHomeomorph.symm ⟨(a t.1).1, t.2⟩
  have hk : ∀ t : S, Sum.inl (k t) = (a t.1).1 := fun t =>
    congrArg Subtype.val
      ((IsEmbedding.inl (X := K) (Y := PUnit.{u + 1})).toHomeomorph.apply_symm_apply
        ⟨(a t.1).1, t.2⟩)
  have hkc : Continuous k :=
    (IsEmbedding.inl (X := K) (Y := PUnit.{u + 1})).toHomeomorph.symm.continuous.comp
      (((continuous_fst.comp a.continuous).comp continuous_subtype_val).subtype_mk _)
  refine continuous_iff_continuousAt.2 fun t => ?_
  by_cases ht : t ∈ S
  · refine ContinuousOn.continuousAt ?_ (hS.2.mem_nhds ht)
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    refine (hg (CompHaus.of S) ⟨fun t => (k t, (a t.1).2), hkc.prodMk
      ((continuous_snd.comp a.continuous).comp continuous_subtype_val)⟩).congr fun t => ?_
    exact congrArg (Sum.elim (fun k => g k (a t.1).2) fun _ => y) (hk t)
  · refine ContinuousOn.continuousAt (s := Sᶜ) ?_ (hS.1.isOpen_compl.mem_nhds ht)
    refine (continuousOn_const (c := y)).congr fun s hs => ?_
    cases hc : (a s).1 with
    | inl k => exact absurd ⟨k, hc.symm⟩ hs
    | inr _ => rfl

/-- The class of `(k, x)` in `K₊ ∧ X V`. -/
def mk (X : Prespectrum.{u, u} A) {K : Type u} [TopologicalSpace K] (V : A) (k : K)
    (x : X.space V) : (X.spaceTensor K).space V :=
  Quot.mk _ (KIfy.of (.inl k, x))

theorem mk_base (X : Prespectrum.{u, u} A) {K : Type u} [TopologicalSpace K] (V : A) (k : K) :
    mk X V k (X.base V) = (X.spaceTensor K).base V :=
  Quot.sound ⟨.inr rfl, .inl rfl⟩

/-- Every point of `K₊ ∧ X V` is the base point or the class of some `(k, x)`. -/
theorem eq_base_or_eq_mk (X : Prespectrum.{u, u} A) {K : Type u} [TopologicalSpace K] (V : A)
    (q : (X.spaceTensor K).space V) :
    q = (X.spaceTensor K).base V ∨ ∃ k x, q = mk X V k x := by
  induction q using Quot.ind with
  | mk p =>
    obtain ⟨k | ⟨⟩, x⟩ := p
    · exact .inr ⟨k, x, rfl⟩
    · exact .inl (Quot.sound ⟨.inl rfl, .inl rfl⟩)

/-- Two maps out of `K₊ ∧ X` are equal if they agree on the classes of the pairs. -/
theorem hom_ext {X Y : Prespectrum.{u, u} A} {K : Type u} [TopologicalSpace K]
    {f g : X.spaceTensor K ⟶ Y} (h : ∀ V k x, f.map V (mk X V k x) = g.map V (mk X V k x)) :
    f = g :=
  Prespectrum.Hom.ext <| funext fun V => ContinuousMap.ext fun q => by
    rcases eq_base_or_eq_mk X V q with rfl | ⟨k, x, rfl⟩
    · exact (f.map_base V).trans (g.map_base V).symm
    · exact h V k x

/-- A family of functions `K × X V → Y V`, continuous on the k-ified products, based and commuting
with the structure maps, gives a map out of `K₊ ∧ X`. -/
def liftHom {X Y : Prespectrum.{u, u} A} {K : Type u} [TopologicalSpace K]
    (g : ∀ V, K → X.space V → Y.space V)
    (hg : ∀ (V : A) (T : CompHaus.{u}) (a : C(T, K × X.space V)),
      Continuous fun t => g V (a t).1 (a t).2)
    (hbase : ∀ V k, g V k (X.base V) = Y.base V)
    (hmap : ∀ (V W : A) h k x a, g W k (X.structureMap V W h (x, a)) =
      Y.structureMap V W h (g V k x, a)) : X.spaceTensor K ⟶ Y where
  map V :=
    ⟨Quot.lift (fun p : KIfy ((K ⊕ PUnit.{u + 1}) × X.space V) =>
        Sum.elim (fun k => g V k p.val.2) (fun _ => Y.base V) p.val.1)
      (by
        have e : ∀ p : (K ⊕ PUnit.{u + 1}) × X.space V,
            (p.1 = .inr .unit ∨ p.2 = X.base V) →
              Sum.elim (fun k => g V k p.2) (fun _ => Y.base V) p.1 = Y.base V := by
          rintro ⟨k | k, x⟩ (hp | hp)
          · cases hp
          · cases hp
            exact hbase V k
          · rfl
          · rfl
        exact fun p q hpq => (e _ hpq.1).trans (e _ hpq.2).symm),
      continuous_quot_lift _ (continuous_from_compactlyGenerated
        (fun p : (K ⊕ PUnit.{u + 1}) × X.space V =>
          Sum.elim (fun k => g V k p.2) (fun _ => Y.base V) p.1)
        fun T a => continuous_sumElim_test (g V) (hg V) (Y.base V) T a)⟩
  map_base _ := rfl
  map_structureMap V W h qa := by
    obtain ⟨q, b⟩ := qa
    induction q using Quot.ind with
    | mk p =>
      obtain ⟨k | k, x⟩ := p
      · exact hmap V W h k x b
      · exact (Y.structureMap_base V W h b).symm

/-- A pairing of `K` and `X` gives a map out of `K₊ ∧ X`. -/
def ofTensorHom {X Y : Prespectrum.{u, u} A} {K : Type u} [TopologicalSpace K]
    (g : TensorHom K X Y) : X.spaceTensor K ⟶ Y :=
  liftHom (fun V k x => g.map V (k, x)) (fun V _ a => (g.map V).continuous.comp a.continuous)
    g.map_base fun V W h k x b => g.map_structureMap V W h k (x, b)

/-- The value of the map given by a pairing. -/
theorem ofTensorHom_mk {X Y : Prespectrum.{u, u} A} {K : Type u} [TopologicalSpace K]
    (g : TensorHom K X Y) (V : A) (k : K) (x : X.space V) :
    (ofTensorHom g).map V (mk X V k x) = g.map V (k, x) :=
  rfl

/-- A map out of `K₊ ∧ X` is continuous on the compact Hausdorff spaces over `K × X V`. -/
theorem continuous_hom_test {X Y : Prespectrum.{u, u} A} {K : Type u} [TopologicalSpace K]
    (f : X.spaceTensor K ⟶ Y) (V : A) (T : CompHaus.{u}) (a : C(T, K × X.space V)) :
    Continuous fun t => f.map V (mk X V (a t).1 (a t).2) :=
  (f.map V).continuous.comp (continuous_quot_mk.comp (KIfy.continuous_of
    ((continuous_inl.comp (continuous_fst.comp a.continuous)).prodMk
      (continuous_snd.comp a.continuous))))

/-- The link to `CoordinateFree.Tensor`: where the products `K × X V` are compactly generated,
`K ⊗ X` is a tensor of `K` and `X` in that sense. -/
theorem exists_tensor_spectrum_eq (X : Spectrum.{u, u} A) (K : Type u) [TopologicalSpace K]
    [∀ V, CompactlyGeneratedSpace (K × X.obj.space V)] :
    ∃ T : Tensor.{u, u, u, u} K X, T.spectrum = X.spaceTensor K := by
  let η := (spectrificationAdjunction A).homEquiv (X.obj.spaceTensor K)
  let unit : TensorHom K X.obj (X.spaceTensor K).obj :=
    { map := fun V => ⟨fun p => (η _ (𝟙 _)).map V (mk X.obj V p.1 p.2),
        continuous_from_compactlyGeneratedSpace _ fun T _ _ _ a ha =>
          continuous_hom_test (η _ (𝟙 _)) V (CompHaus.of T) ⟨a, ha⟩⟩
      map_base := fun V k => by
        change (η _ (𝟙 _)).map V (mk X.obj V k _) = _
        rw [mk_base]
        exact (η _ (𝟙 _)).map_base V
      map_structureMap := fun V W h k p =>
        (η _ (𝟙 _)).map_structureMap V W h (mk X.obj V k p.1, p.2) }
  refine ⟨{ spectrum := X.spaceTensor K, unit := unit, universal := ?_ }, rfl⟩
  intro Y g
  refine ⟨(η Y).symm (ofTensorHom g), fun V => ?_, fun f hf => ?_⟩
  · refine ContinuousMap.ext fun p => ?_
    have e := (η Y).apply_symm_apply (ofTensorHom g)
    rw [Adjunction.homEquiv_unit] at e
    have e2 := congrArg (fun q : X.obj.spaceTensor K ⟶ Y.obj => q.map V (mk X.obj V p.1 p.2)) e
    exact e2
  · apply (η Y).injective
    rw [Equiv.apply_symm_apply]
    refine hom_ext fun V k x => ?_
    simp only [η, Adjunction.homEquiv_unit]
    exact congrArg (fun q : C(K × X.obj.space V, Y.obj.space V) => q (k, x)) (hf V)

/-- The adjunction `Hom(K ⊗ X, Y) = Hom(X, Y^K)` for a compactly generated space `K` and a
spectrum `X` with compactly generated levels. -/
def tensorCotensorEquiv (X Y : Spectrum.{u, u} A) (K : Type u) [TopologicalSpace K]
    [CompactlyGeneratedSpace K] [∀ V, CompactlyGeneratedSpace (X.obj.space V)] :
    (X.spaceTensor K ⟶ Y) ≃ (X ⟶ Y.spaceCotensor K) :=
  ((spectrificationAdjunction A).homEquiv _ Y).trans
    { toFun := fun f =>
        let φ : ∀ V, X.obj.space V → TestMap K (Y.obj.space V) := fun V x =>
          (⟨fun k => f.map V (mk X.obj V k x), continuous_from_compactlyGeneratedSpace _
            fun T _ _ _ a ha =>
              continuous_hom_test f V (CompHaus.of T) ⟨fun t => (a t, x),
                ha.prodMk continuous_const⟩⟩ : C(K, Y.obj.space V))
        ObjectProperty.homMk
          { map := fun V => ⟨φ V, TestMap.continuous_rng fun T g =>
              continuous_from_compactlyGeneratedSpace _ fun D _ _ _ d hd =>
                (ContinuousMap.curry ⟨fun p : D × T => f.map V (mk X.obj V (g p.2) (d p.1)),
                  continuous_hom_test f V (CompHaus.of (D × T))
                    ⟨fun p => (g p.2, d p.1), (g.continuous.comp continuous_snd).prodMk
                      (hd.comp continuous_fst)⟩⟩).continuous⟩
            map_base := fun V => ContinuousMap.ext fun k => by
              change f.map V (mk X.obj V k _) = Y.obj.base V
              rw [mk_base]
              exact f.map_base V
            map_structureMap := fun V W h p => ContinuousMap.ext fun k =>
              f.map_structureMap V W h (mk X.obj V k p.1, p.2) }
      invFun := fun f => liftHom
        (fun V k x => TestMap.toMap (K := K) (Y := Y.obj.space V) (f.hom.map V x) k)
        (fun V T a => by
          let g : C(T, K) := ⟨fun t => (a t).1, continuous_fst.comp a.continuous⟩
          have h1 : Continuous fun t : T =>
              ((TestMap.toMap (K := K) (Y := Y.obj.space V)
                (f.hom.map V (a t).2)).comp g, t) :=
            (((TestMap.continuous_comp T g).comp (f.hom.map V).continuous).comp
              (continuous_snd.comp a.continuous)).prodMk continuous_id
          exact continuous_eval.comp h1)
        (fun V k => DFunLike.congr_fun (F := C(K, Y.obj.space V)) (f.hom.map_base V) k)
        (fun V W h k x b =>
          DFunLike.congr_fun (F := C(K, Y.obj.space W)) (f.hom.map_structureMap V W h (x, b)) k)
      left_inv := fun f => hom_ext fun V k x => rfl
      right_inv := fun f => ObjectProperty.hom_ext _ (Prespectrum.Hom.ext <| funext fun V =>
        ContinuousMap.ext fun x => ContinuousMap.ext fun k => rfl) }

/-- For a Hausdorff space `K` the topology of the levels of the cotensor is the compact-open
one: the levels are those of `CoordinateFree.Prespectrum.cotensor`. -/
theorem isHomeomorph_toMap {K : Type v} [TopologicalSpace K] [T2Space K] {Y : Type w}
    [TopologicalSpace Y] : IsHomeomorph (TestMap.toMap : TestMap K Y → C(K, Y)) := by
  let e : TestMap K Y ≃ₜ C(K, Y) :=
    { toFun := TestMap.toMap
      invFun := fun f => f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ContinuousMap.continuous_compactOpen.2 fun C hC O hO => by
        have : CompactSpace C := isCompact_iff_compactSpace.1 hC
        let g : C(CompHaus.of C, K) := ⟨Subtype.val, continuous_subtype_val⟩
        have h := (TestMap.continuous_comp (Y := Y) _ g).isOpen_preimage _
          (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hO)
        convert h using 1
        ext f
        exact ⟨fun hf x _ => hf x.2, fun hf x hx => hf (x := ⟨x, hx⟩) trivial⟩
      continuous_invFun := TestMap.continuous_rng fun T g =>
        ContinuousMap.continuous_precomp g }
  exact e.isHomeomorph

/-- The value at a point: `X^* = X`. -/
def cotensorPUnitIso (X : Spectrum.{u, u} A) : X.spaceCotensor PUnit.{u + 1} ≅ X where
  hom := ObjectProperty.homMk
    ⟨fun V => (⟨fun f => f.toMap PUnit.unit, TestMap.continuous_eval _⟩ :
        C(TestMap PUnit.{u + 1} (X.obj.space V), X.obj.space V)), fun _ => rfl,
      fun _ _ _ _ => rfl⟩
  inv := ObjectProperty.homMk
    ⟨fun V => (⟨fun x => ContinuousMap.const _ x, TestMap.continuous_rng fun _ _ =>
        ContinuousMap.continuous_const'⟩ :
        C(X.obj.space V, TestMap PUnit.{u + 1} (X.obj.space V))), fun _ => rfl,
      fun _ _ _ _ => rfl⟩
  hom_inv_id := ObjectProperty.hom_ext _ (Prespectrum.Hom.ext <| funext fun V =>
    ContinuousMap.ext fun f => ContinuousMap.ext fun _ => rfl)
  inv_hom_id := ObjectProperty.hom_ext _ (Prespectrum.Hom.ext <| funext fun V =>
    ContinuousMap.ext fun x => rfl)

/-- The value at a point: maps out of `* ⊗ X` are the maps out of `X`. -/
def tensorPUnitEquiv (X Y : Spectrum.{u, u} A) [∀ V, CompactlyGeneratedSpace (X.obj.space V)] :
    (X.spaceTensor PUnit.{u + 1} ⟶ Y) ≃ (X ⟶ Y) :=
  (tensorCotensorEquiv X Y PUnit).trans (Iso.homToEquiv (cotensorPUnitIso Y))

/-- The value at the empty space: there is one map out of `∅ ⊗ X`, which is a zero spectrum. -/
theorem subsingleton_tensor_empty (X Y : Spectrum.{u, u} A) :
    Subsingleton (X.spaceTensor PEmpty.{u + 1} ⟶ Y) :=
  ((spectrificationAdjunction A).homEquiv _ Y).subsingleton_congr.2
    ⟨fun _ _ => hom_ext fun _ k _ => k.elim⟩

/-- The value at the empty space: `X^∅` is a point at every level. -/
theorem subsingleton_cotensor_empty (X : Spectrum.{u, u} A) (V : A) :
    Subsingleton ((X.spaceCotensor PEmpty.{u + 1}).obj.space V) :=
  ⟨fun _ _ => ContinuousMap.ext fun k => k.elim⟩

/-- The value at two points: a point of `X^{* ⊔ *}` is a pair of points of `X`. -/
theorem bijective_cotensor_two (X : Spectrum.{u, u} A) (V : A) :
    Function.Bijective fun f : C(PUnit.{u + 1} ⊕ PUnit.{u + 1}, X.obj.space V) =>
      ((f (.inl .unit), f (.inr .unit)) : X.obj.space V × X.obj.space V) := by
  refine ⟨fun f g h => ContinuousMap.ext ?_, fun p => ⟨⟨Sum.elim (fun _ => p.1) fun _ => p.2,
    continuous_const.sumElim continuous_const⟩, rfl⟩⟩
  rintro (⟨⟩ | ⟨⟩)
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- The maps of `X^K` are unbased: some point of the two-point cotensor of a spectrum of functions
takes the base point at one point and another value at the other. -/
theorem exists_cotensor_two_not_const (V : A) :
    ∃ f : ((Models.cofreeSpectrum A).spaceCotensor (PUnit.{u + 1} ⊕ PUnit.{u + 1})).obj.space V,
      let g : C(PUnit.{u + 1} ⊕ PUnit.{u + 1}, (Models.cofreeSpectrum A).obj.space V) := f
      g (.inl .unit) = (Models.cofreeSpectrum A).obj.base V ∧
        g (.inr .unit) ≠ (Models.cofreeSpectrum A).obj.base V := by
  obtain ⟨f, hf⟩ := (bijective_cotensor_two (Models.cofreeSpectrum A) V).surjective
    ((Models.cofreeSpectrum A).obj.base V, Models.origin A V)
  exact ⟨f, congrArg Prod.fst hf, fun h =>
    Models.origin_ne_base A V ((congrArg Prod.snd hf).symm.trans h)⟩

/-- A non-trivial spectrum: on a universe, `* ⊗ X` and `∅ ⊗ X` differ for the spectrum of
functions. -/
theorem not_nonempty_iso_tensor_empty [Nonempty A] :
    ¬ Nonempty ((Models.cofreeSpectrum A).spaceTensor PUnit.{u + 1} ≅
      (Models.cofreeSpectrum A).spaceTensor PEmpty.{u + 1}) := by
  rintro ⟨e⟩
  obtain ⟨V⟩ := ‹Nonempty A›
  let X := Models.cofreeSpectrum A
  have := subsingleton_tensor_empty X X
  let η := (spectrificationAdjunction A).homEquiv (X.obj.spaceTensor PUnit.{u + 1}) X
  let proj : TensorHom PUnit.{u + 1} X.obj X.obj :=
    { map := fun V => ContinuousMap.snd
      map_base := fun _ _ => rfl
      map_structureMap := fun _ _ _ _ _ => rfl }
  have h := η.symm.injective ((Iso.homFromEquiv e).injective
    (Subsingleton.elim (Iso.homFromEquiv e (η.symm (ofTensorHom proj)))
      (Iso.homFromEquiv e (η.symm (Prespectrum.constHom _ _)))))
  exact Models.origin_ne_base A V (congrArg (fun f : X.obj.spaceTensor PUnit.{u + 1} ⟶ X.obj =>
    f.map V (mk X.obj V PUnit.unit (Models.origin A V))) h)

end

end CoordinateFree.SpaceTensorSanity

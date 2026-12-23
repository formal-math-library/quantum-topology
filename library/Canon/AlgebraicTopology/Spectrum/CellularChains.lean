import Canon.Algebra.Homology.SpectralSequence.ExactCouple
import Canon.Algebra.Homology.SpectralSequence.Filtered
import Canon.AlgebraicTopology.Spectrum.SpaceAction
import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.DFinsupp

open CategoryTheory Limits unitInterval OnePoint
open scoped DirectSum

universe u v w

noncomputable section

namespace CoordinateFree.Spectrum

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- `p : E ⟶ Q` exhibits `Q` as the quotient `E/F` of `i : F ⟶ E`: the square `F → E → Q`,
`F → * → Q` is a pushout in `SA` for some zero spectrum `*`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Ch. VIII §1, unnumbered prose
(p. 385).
Catalogue: ht-def-cellular-chain-complex-3. -/
def IsQuotient {F E Q : Spectrum.{u, v} A} (i : F ⟶ E) (p : E ⟶ Q) : Prop :=
  ∃ (Z : Spectrum.{u, v} A) (hZ : IsZero Z), IsPushout i (hZ.from_ F) p (hZ.to_ Q)

/-- The basic cell `S^q → CS^q = S^q ∧ I` (`I` based at `1`, `q ∈ ℤ`), `x ↦ [x, 0]`, of dimension
`q + 1`, indexed by a sphere spectrum `S^q` and its cone.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Ch. VIII §1, unnumbered prose
(p. 385).
Catalogue: ht-def-cellular-chain-complex-3. -/
def basicCell (a : Σ q : ℤ, Σ S : IntSphereSpectrum.{u, v} A q,
    SmashWithSpace.{u, 0, v} S.spectrum (1 : I)) : a.2.1.spectrum ⟶ a.2.2.spectrum :=
  ObjectProperty.homMk
    ⟨fun V => (a.2.2.unit.map V).comp ((ContinuousMap.id _).prodMk (.const _ 0)),
      fun V => a.2.2.unit.map_base_left V 0, fun V W h p => a.2.2.unit.map_structureMap V W h p 0⟩

/-- `i : F ⟶ E` is a relative basic-cell complex (Mathlib's `RelativeCellComplex` for `basicCell`,
indexed by `ℕ`): `E` is `F` with basic cells `S^q → CS^q` attached in countably many rounds, each
round along maps into the previous one. These are the inclusions of subcomplexes, the
cofibrations along which `k_*` has long exact sequences.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Ch. VIII §1, unnumbered prose
(p. 385).
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence-4. -/
def IsCellAttachment {F E : Spectrum.{u, v} A} (i : F ⟶ E) : Prop :=
  Nonempty (HomotopicalAlgebra.RelativeCellComplex.{v} (fun _ : ℕ => basicCell (A := A)) i)

/-- The end inclusion `E → E ∧ I₊`, `x ↦ [x, t]` (`t ∈ I`), of a cylinder `E ∧ I₊` (`I₊ = I ⊔ ∞`
based at `∞`); maps `f₀, f₁ : E → E'` are homotopic when `fₜ = h ∘ (x ↦ [x, t])` for one
`h : E ∧ I₊ → E'`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Ch. VIII §1, p. 389,
unnumbered prose (continues past p. 389).
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence-4. -/
def cylinderInclusion {E : Spectrum.{u, v} A} (C : SmashWithSpace.{u, 0, v} E (∞ : OnePoint I))
    (t : I) : E ⟶ C.spectrum :=
  ObjectProperty.homMk
    ⟨fun V => (C.unit.map V).comp ((ContinuousMap.id _).prodMk (.const _ (t : OnePoint I))),
      fun V => C.unit.map_base_left V t, fun V W h p => C.unit.map_structureMap V W h p t⟩

variable (A) in
/-- A homology theory `k_*` on spectra with coefficients in `R`: functors `k_n : SA ⥤ ModuleCat R`
(`n ∈ ℤ`) and, for every quotient `F → E → E/F` of a relative basic-cell complex `i : F → E`, a
connecting map `∂ : k_n(E/F) → k_m(F)` (`m + 1 = n`), natural in maps of such sequences, making
`k_n(F) → k_n(E) → k_n(E/F) → k_m(F) → k_m(E)` exact; `k_n` is homotopy invariant (the two end
inclusions `E → E ∧ I₊` induce the same map), additive (`⨁ k_n(E_j) ≅ k_n(∐ E_j)`), and preserves
the colimit of a sequence `E_{m-1} → E_m` (`m ∈ ℤ`) of relative basic-cell complexes
(`k_n(colim E_m) = colim k_n(E_m)`, as for the colimit of a CW filtration).
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Ch. VIII §1, p. 389,
unnumbered prose (continues past p. 389).
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence-4. -/
structure HomologyTheory (R : Type w) [CommRing R] where
  /-- The functor `k_n`. -/
  obj : ℤ → Spectrum.{u, v} A ⥤ ModuleCat.{w} R
  /-- The connecting map `∂ : k_n(E/F) → k_m(F)`, `m + 1 = n`. -/
  δ : ∀ (n m : ℤ), m + 1 = n → ∀ {F E Q : Spectrum.{u, v} A} (i : F ⟶ E) (p : E ⟶ Q),
    IsCellAttachment i → IsQuotient i p → ((obj n).obj Q ⟶ (obj m).obj F)
  /-- Naturality of `∂` in maps of cofibre sequences. -/
  δ_naturality : ∀ n m h {F E Q F' E' Q' : Spectrum.{u, v} A} (i : F ⟶ E) (p : E ⟶ Q)
    (i' : F' ⟶ E') (p' : E' ⟶ Q') (hi : IsCellAttachment i) (hq : IsQuotient i p)
    (hi' : IsCellAttachment i') (hq' : IsQuotient i' p') (f : F ⟶ F') (g : E ⟶ E')
    (q : Q ⟶ Q'), i ≫ g = f ≫ i' → p ≫ q = g ≫ p' →
    δ n m h i p hi hq ≫ (obj m).map f = (obj n).map q ≫ δ n m h i' p' hi' hq'
  /-- Exactness at `k_n(E)`. -/
  exact_map_map : ∀ n {F E Q : Spectrum.{u, v} A} (i : F ⟶ E) (p : E ⟶ Q), IsCellAttachment i →
    IsQuotient i p → Function.Exact ((obj n).map i).hom ((obj n).map p).hom
  /-- Exactness at `k_n(E/F)`. -/
  exact_map_δ : ∀ n m h {F E Q : Spectrum.{u, v} A} (i : F ⟶ E) (p : E ⟶ Q)
    (hi : IsCellAttachment i) (hq : IsQuotient i p),
    Function.Exact ((obj n).map p).hom (δ n m h i p hi hq).hom
  /-- Exactness at `k_m(F)`. -/
  exact_δ_map : ∀ n m h {F E Q : Spectrum.{u, v} A} (i : F ⟶ E) (p : E ⟶ Q)
    (hi : IsCellAttachment i) (hq : IsQuotient i p),
    Function.Exact (δ n m h i p hi hq).hom ((obj m).map i).hom
  /-- Homotopy invariance: `k_n(x ↦ [x, 0]) = k_n(x ↦ [x, 1])` for a cylinder `E ∧ I₊`. -/
  map_cylinderInclusion : ∀ n {E : Spectrum.{u, v} A} (C : SmashWithSpace.{u, 0, v} E (∞ : OnePoint I)),
    (obj n).map (cylinderInclusion C 0) = (obj n).map (cylinderInclusion C 1)
  /-- Additivity: `⨁_j k_n(E_j) → k_n(∐_j E_j)` is bijective. -/
  bijective_toModule : ∀ n {J : Type v} [DecidableEq J] (X : J → Spectrum.{u, v} A) (c : Cofan X),
    IsColimit c → Function.Bijective (DirectSum.toModule R J ((obj n).obj c.pt)
      fun j => ((obj n).map (c.inj j)).hom)
  /-- `k_n` preserves the colimit of a sequence `E_{m-1} → E_m` of relative basic-cell complexes. -/
  isColimit_mapCocone : ∀ n (G : ℤ ⥤ Spectrum.{u, v} A) (c : Cocone G), IsColimit c →
    (∀ m : ℤ, IsCellAttachment (G.map (homOfLE (show m - 1 ≤ m by omega)))) →
    Nonempty (IsColimit ((obj n).mapCocone c))

/-- A CW spectrum `E` filtered by subcomplexes `E_n` (`n ∈ ℤ`): a cell structure of `E` from `*`
(a relative basic-cell complex `* → E` indexed by `ℕ`) and a sequence `E_{n-1} → E_n` of
subobjects of `E` with colimit `E`, `E_n` the subcomplex of the cells attached by stage `n` (it is
generated by the cells it contains, and each cell lies in `E_n` exactly from some `n` on), each
step a relative basic-cell complex, and chosen quotients `E_n/E_{n-1}`. No bound below: `E_n` need
not be `*` for any `n` (skeletal filtrations of CW spectra that are not bounded below).
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Ch. VIII §1, unnumbered prose
(p. 385).
Catalogue: ht-def-cellular-chain-complex-3. -/
structure CWFiltration (E : Spectrum.{u, v} A) where
  /-- The zero spectrum `*`. -/
  zero : Spectrum.{u, v} A
  isZero_zero : IsZero zero
  /-- The cell structure of `E` from `*`: basic cells `S^q → CS^q` attached in rounds `j ∈ ℕ`. -/
  cells : HomotopicalAlgebra.RelativeCellComplex.{v} (fun _ : ℕ => basicCell (A := A))
    (isZero_zero.to_ E)
  /-- The subcomplexes `E_n` and inclusions `E_m → E_n` (`m ≤ n`). -/
  stage : ℤ ⥤ Spectrum.{u, v} A
  /-- The inclusions `E_n → E`. -/
  incl : stage ⟶ (Functor.const ℤ).obj E
  /-- `E = colim E_n`. -/
  isColimit : IsColimit (Cocone.mk E incl)
  /-- `E_n → E` is a subobject. -/
  mono_incl : ∀ n, Mono (incl.app n)
  /-- Each cell `γ` of `E` lies in `E_n` (its inclusion factors through `E_n → E`) exactly for
  `n ≥ n₀`. -/
  mem_stage : ∀ γ : cells.Cells, ∃ n₀ : ℤ, ∀ n : ℤ, (∃ a, a ≫ incl.app n = γ.ι) ↔ n₀ ≤ n
  /-- `E_n` is generated by the cells it contains: maps out of `E_n` agreeing on them agree. -/
  hom_ext : ∀ (n : ℤ) {Z : Spectrum.{u, v} A} (φ₁ φ₂ : stage.obj n ⟶ Z),
    (∀ (γ : cells.Cells) (a : _ ⟶ stage.obj n), a ≫ incl.app n = γ.ι → a ≫ φ₁ = a ≫ φ₂) →
    φ₁ = φ₂
  /-- `E_{n-1} → E_n` is a relative basic-cell complex. -/
  step : ∀ n : ℤ, HomotopicalAlgebra.RelativeCellComplex.{v} (fun _ : ℕ => basicCell (A := A))
    (stage.map (homOfLE (show n - 1 ≤ n by omega) : (n - 1 : ℤ) ⟶ n))
  /-- The quotient `E_n/E_{n-1}`. -/
  quotient : ℤ → Spectrum.{u, v} A
  /-- The projection `E_n → E_n/E_{n-1}`. -/
  proj : ∀ n, stage.obj n ⟶ quotient n
  /-- `E_{n-1} → E_n → E_n/E_{n-1}` is a quotient. -/
  isQuotient : ∀ n : ℤ, IsQuotient (stage.map (homOfLE (by omega : n - 1 ≤ n))) (proj n)

namespace CWFiltration

variable {E : Spectrum.{u, v} A} {R : Type w} [CommRing R]

/-- The cellular chain complex of a filtered CW spectrum with coefficients in a homology theory
`k`: `C_n = k_n(E_n/E_{n-1})`,
`∂ : k_n(E_n/E_{n-1}) → k_{n-1}(E_{n-1}) → k_{n-1}(E_{n-1}/E_{n-2})` the connecting map of the
cofibre sequence followed by the projection. LMS's `C_*E`: skeletal, `k = HZ_*`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Ch. VIII §1, unnumbered prose
(p. 385).
Catalogue: ht-def-cellular-chain-complex-3. -/
def cellularChains (F : CWFiltration E) (k : HomologyTheory A R) :
    ChainComplex (ModuleCat.{w} R) ℤ where
  X n := (k.obj n).obj (F.quotient n)
  d i j := if h : j + 1 = i then k.δ i j h _ _ ⟨F.step i⟩ (F.isQuotient i) ≫
      (k.obj j).map (F.stage.map (homOfLE (by omega : i - 1 ≤ j)) ≫ F.proj j) else 0
  shape i j h := dif_neg h
  d_comp_d' i j l hij hjl := by
    have h0 : (k.obj j).map (F.proj j) ≫ k.δ j l hjl _ _ ⟨F.step j⟩ (F.isQuotient j) = 0 :=
      ModuleCat.hom_ext (LinearMap.ext fun x =>
        (k.exact_map_δ j l hjl _ _ ⟨F.step j⟩ (F.isQuotient j)).apply_apply_eq_zero x)
    rw [dif_pos (show j + 1 = i from hij), dif_pos (show l + 1 = j from hjl)]
    simp only [Functor.map_comp, Category.assoc, reassoc_of% h0, zero_comp, comp_zero]

/-- A map of filtered CW spectra (a filtration-preserving map): maps `E_n → E'_n` of the stages,
natural in `n`, and maps `E_n/E_{n-1} → E'_n/E'_{n-1}` compatible with the projections.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Ch. VIII §1, unnumbered prose
(p. 385).
Catalogue: ht-def-cellular-chain-complex-3. -/
structure Hom {E' : Spectrum.{u, v} A} (F : CWFiltration E) (F' : CWFiltration E') where
  /-- The maps `E_n → E'_n`. -/
  stage : F.stage ⟶ F'.stage
  /-- The maps `E_n/E_{n-1} → E'_n/E'_{n-1}`. -/
  quotient : ∀ n, F.quotient n ⟶ F'.quotient n
  /-- `E_n → E_n/E_{n-1} → E'_n/E'_{n-1}` is `E_n → E'_n → E'_n/E'_{n-1}`. -/
  proj_comp : ∀ n, F.proj n ≫ quotient n = stage.app n ≫ F'.proj n

/-- The identity map of a filtered CW spectrum.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Ch. VIII §1, unnumbered prose
(p. 385).
Catalogue: ht-def-cellular-chain-complex-3. -/
def Hom.id (F : CWFiltration E) : Hom F F where
  stage := 𝟙 _
  quotient _ := 𝟙 _
  proj_comp _ := by simp only [Category.comp_id, NatTrans.id_app, Category.id_comp]

/-- The composite of maps of filtered CW spectra.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Ch. VIII §1, unnumbered prose
(p. 385).
Catalogue: ht-def-cellular-chain-complex-3. -/
def Hom.comp {E' E'' : Spectrum.{u, v} A} {F : CWFiltration E} {F' : CWFiltration E'}
    {F'' : CWFiltration E''} (φ : Hom F F') (ψ : Hom F' F'') : Hom F F'' where
  stage := φ.stage ≫ ψ.stage
  quotient n := φ.quotient n ≫ ψ.quotient n
  proj_comp n := by
    rw [← Category.assoc, φ.proj_comp, Category.assoc, ψ.proj_comp, NatTrans.comp_app,
      Category.assoc]

/-- The chain map `C_*(E; k) → C_*(E'; k)` of a map of filtered CW spectra: `k_n` of the maps
`E_n/E_{n-1} → E'_n/E'_{n-1}` (a chain map by naturality of `∂`).
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Ch. VIII §1, unnumbered prose
(p. 385).
Catalogue: ht-def-cellular-chain-complex-3. -/
def cellularChains.map {E' : Spectrum.{u, v} A} {F : CWFiltration E} {F' : CWFiltration E'}
    (φ : Hom F F') (k : HomologyTheory A R) : F.cellularChains k ⟶ F'.cellularChains k where
  f n := (k.obj n).map (φ.quotient n)
  comm' i j hij := by
    have hij' : j + 1 = i := hij
    have hδ := k.δ_naturality i j hij' _ _ _ _ ⟨F.step i⟩ (F.isQuotient i) ⟨F'.step i⟩
      (F'.isQuotient i) (φ.stage.app _) (φ.stage.app i) (φ.quotient i) (φ.stage.naturality _)
      (φ.proj_comp i)
    have h₁ : F.stage.map (homOfLE (by omega : i - 1 ≤ j)) ≫ F.proj j ≫ φ.quotient j =
        φ.stage.app (i - 1) ≫ F'.stage.map (homOfLE (by omega : i - 1 ≤ j)) ≫ F'.proj j := by
      rw [φ.proj_comp, ← Category.assoc, φ.stage.naturality, Category.assoc]
    simp only [cellularChains, dif_pos hij']
    rw [← reassoc_of% hδ, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      Category.assoc, h₁]

/-- The exact couple of a filtered CW spectrum under `k_*`: `D = ⨁_{(s,n)} k_n(E_s)`,
`E = ⨁_{(s,n)} k_n(E_s/E_{s-1})`, `i : k_n(E_{s-1}) → k_n(E_s)` and
`j : k_n(E_s) → k_n(E_s/E_{s-1})` induced by inclusion and projection,
`k = ∂ : k_n(E_s/E_{s-1}) → k_{n-1}(E_{s-1})`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Ch. VIII §1, p. 389,
unnumbered prose (continues past p. 389).
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence-4. -/
def exactCouple (F : CWFiltration E) (k : HomologyTheory A R) : ExactCouple.{w, w} R :=
  have hsum {M N P : ℤ × ℤ → Type w} [∀ x, AddCommGroup (M x)] [∀ x, Module R (M x)]
      [∀ x, AddCommGroup (N x)] [∀ x, Module R (N x)] [∀ x, AddCommGroup (P x)]
      [∀ x, Module R (P x)] (f : ∀ x, M x →ₗ[R] N x) (g : ∀ x, N x →ₗ[R] P x)
      (h : ∀ x, Function.Exact (f x) (g x)) :
      Function.Exact (DirectSum.lmap f) (DirectSum.lmap g) := by
    refine LinearMap.exact_iff.2 ?_
    show LinearMap.ker (DFinsupp.mapRange.linearMap g) =
      LinearMap.range (DFinsupp.mapRange.linearMap f)
    rw [DFinsupp.ker_mapRangeLinearMap, DFinsupp.range_mapRangeLinearMap,
      show (fun x => LinearMap.ker (g x)) = fun x => LinearMap.range (f x) from
        funext fun x => (h x).linearMap_ker_eq]
  let e₁ : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun x => (x.1 + 1, x.2), fun x => (x.1 - 1, x.2),
    fun _ => by simp only [add_sub_cancel_right, Prod.mk.eta],
    fun _ => by simp only [sub_add_cancel, Prod.mk.eta]⟩
  let e₂ : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun x => (x.1 + 1, x.2 + 1), fun x => (x.1 - 1, x.2 - 1),
    fun _ => by simp only [add_sub_cancel_right, Prod.mk.eta],
    fun _ => by simp only [sub_add_cancel, Prod.mk.eta]⟩
  let L₁ := DirectSum.lequivCongrLeft R
    (M := fun x : ℤ × ℤ => ((k.obj x.2).obj (F.stage.obj x.1) : Type w)) e₁
  let L₂ := DirectSum.lequivCongrLeft R
    (M := fun x : ℤ × ℤ => ((k.obj x.2).obj (F.stage.obj x.1) : Type w)) e₂
  let a := fun z : ℤ × ℤ => ((k.obj z.2).map (F.stage.map (homOfLE (by omega : z.1 - 1 ≤ z.1)))).hom
  let c := fun z : ℤ × ℤ =>
    (k.δ z.2 (z.2 - 1) (Int.sub_add_cancel z.2 1) _ _ ⟨F.step z.1⟩ (F.isQuotient z.1)).hom
  { D := ModuleCat.of R (⨁ x : ℤ × ℤ, (k.obj x.2).obj (F.stage.obj x.1))
    E := ModuleCat.of R (⨁ x : ℤ × ℤ, (k.obj x.2).obj (F.quotient x.1))
    i := ModuleCat.ofHom (DirectSum.lmap a ∘ₗ L₁.toLinearMap)
    j := ModuleCat.ofHom (DirectSum.lmap fun z => ((k.obj z.2).map (F.proj z.1)).hom)
    k := ModuleCat.ofHom (L₂.symm.toLinearMap ∘ₗ DirectSum.lmap c)
    exact_ij := LinearEquiv.precomp_exact_iff_exact.2
      (hsum _ _ fun z => k.exact_map_map z.2 _ _ ⟨F.step z.1⟩ (F.isQuotient z.1))
    exact_jk := LinearEquiv.postcomp_exact_iff_exact.2 (hsum _ _ fun z =>
      k.exact_map_δ z.2 (z.2 - 1) (Int.sub_add_cancel z.2 1) _ _ ⟨F.step z.1⟩ (F.isQuotient z.1))
    exact_ki := by
      let e₃ : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun x => (x.1, x.2 + 1), fun x => (x.1, x.2 - 1),
        fun _ => by simp only [add_sub_cancel_right, Prod.mk.eta],
        fun _ => by simp only [sub_add_cancel, Prod.mk.eta]⟩
      let L₃ := DirectSum.lequivCongrLeft R
        (M := fun x : ℤ × ℤ => ((k.obj x.2).obj (F.stage.obj x.1) : Type w)) e₃
      have e : DirectSum.lmap a ∘ₗ L₁.toLinearMap = L₃.symm.toLinearMap ∘ₗ
          DirectSum.lmap (fun z : ℤ × ℤ => a (z.1, z.2 - 1)) ∘ₗ L₂.toLinearMap := by
        refine LinearMap.ext fun y => ?_
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [LinearEquiv.eq_symm_apply]
        exact DFinsupp.ext fun _ => rfl
      show Function.Exact (L₂.symm.toLinearMap ∘ₗ DirectSum.lmap c)
        (DirectSum.lmap a ∘ₗ L₁.toLinearMap)
      rw [e, ← LinearMap.comp_assoc]
      exact (LinearEquiv.conj_symm_exact_iff_exact _ _ L₂).2
        (LinearEquiv.postcomp_exact_iff_exact.2 (hsum _ _ fun z =>
          k.exact_δ_map z.2 (z.2 - 1) (Int.sub_add_cancel z.2 1) _ _ ⟨F.step z.1⟩
            (F.isQuotient z.1))) }

/-- The Atiyah–Hirzebruch (cellular) spectral sequence `{E^r(E; k)}` (`r ≥ 1`) of a filtered CW
spectrum: the spectral sequence of `exactCouple`, with `E¹_{s,t} = k_{s+t}(E_s/E_{s-1})` (the
summand `(s, s + t)`) and `d¹ = k_{s+t}(∂)`; the bigrading of `E^r` is `pageBigrading (r - 1)`,
with `d^r` of bidegree `(-r, r - 1)`. It converges to `k_{s+t}(E)` when the filtration is bounded
below (`E_s = *` for `s ≪ 0`); without a bound below it need not: the tail filtration of the
telescope of `S⁰ → S⁰ → ⋯` has every `E_s/E_{s-1}` contractible, so `E¹ = 0`, while
`k_*(E) = k_*(S⁰)`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Ch. VIII §1, p. 389,
unnumbered prose (continues past p. 389).
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence-4. -/
def atiyahHirzebruch (F : CWFiltration E) (k : HomologyTheory A R) :
    SpectralSequence (ModuleCat.{w} R) (fun _ => ComplexShape.unitLoop) 1 :=
  (F.exactCouple k).spectralSequence

/-- The standard bigrading of the exact couple of a filtered CW spectrum:
`D_{s,t} = k_{s+t}(E_s)` and `E_{s,t} = E¹_{s,t} = k_{s+t}(E_s/E_{s-1})`, the summands at
`(s, n) = (s, s + t)`, with `i`, `j`, `k` of bidegrees `(1, -1)`, `(0, 0)`, `(-1, 0)`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Ch. VIII §1, p. 389,
unnumbered prose (continues past p. 389).
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence-4. -/
def standardBigrading (F : CWFiltration E) (k : HomologyTheory A R) :
    (F.exactCouple k).StandardBigrading :=
  have hmem {M : ℤ × ℤ → Type w} [∀ x, AddCommGroup (M x)] [∀ x, Module R (M x)]
      (i : ℤ × ℤ) (y : ⨁ x, M x) :
      y ∈ LinearMap.range (DirectSum.lof R (ℤ × ℤ) M i) ↔ ∀ j ≠ i, y j = 0 := by
    refine ⟨?_, fun h => ⟨y i, DFinsupp.ext fun j => ?_⟩⟩
    · rintro ⟨z, rfl⟩ j hj
      exact DFinsupp.single_eq_of_ne hj
    · by_cases hj : j = i
      · subst hj; exact DFinsupp.single_eq_same
      · exact (DFinsupp.single_eq_of_ne hj).trans (h j hj).symm
  have hint {M : ℤ × ℤ → Type w} [∀ x, AddCommGroup (M x)] [∀ x, Module R (M x)] :
      DirectSum.IsInternal fun x : ℤ × ℤ =>
        LinearMap.range (DirectSum.lof R (ℤ × ℤ) M (x.1, x.1 + x.2)) := by
    have h0 : iSupIndep fun x => LinearMap.range (DirectSum.lof R (ℤ × ℤ) M x) := by
      refine iSupIndep_def.2 fun i => Submodule.disjoint_def.2 fun y hy hy' => ?_
      have hc : y ∈ LinearMap.ker (DirectSum.component R (ℤ × ℤ) M i) :=
        (iSup₂_le fun j hj => by
          rintro _ ⟨z, rfl⟩
          exact DFinsupp.single_eq_of_ne (Ne.symm hj) :
          _ ≤ LinearMap.ker (DirectSum.component R (ℤ × ℤ) M i)) hy'
      refine DFinsupp.ext fun j => ?_
      by_cases hj : j = i
      · subst hj; exact hc
      · exact (hmem i y).1 hy j hj
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨h0.comp (f := fun x : ℤ × ℤ => (x.1, x.1 + x.2)) fun x y h => ?_,
      (Function.Surjective.iSup_comp (f := fun x : ℤ × ℤ => (x.1, x.1 + x.2))
        (fun y => ⟨(y.1, y.2 - y.1), by simp only [add_sub_cancel, Prod.mk.eta]⟩)
          fun x => LinearMap.range (DirectSum.lof R (ℤ × ℤ) M x)).trans
        DFinsupp.iSup_range_lsingle⟩
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)
  have hlof {M : ℤ × ℤ → Type w} [∀ x, AddCommGroup (M x)] [∀ x, Module R (M x)]
      {i i' : ℤ × ℤ} (h : i' = i) (z : M i') : DirectSum.lof R (ℤ × ℤ) M i' z ∈
        LinearMap.range (DirectSum.lof R (ℤ × ℤ) M i) := by
    subst h; exact LinearMap.mem_range_self _ z
  { gradeD x := LinearMap.range (DirectSum.lof R (ℤ × ℤ)
      (fun z => ((k.obj z.2).obj (F.stage.obj z.1) : Type w)) (x.1, x.1 + x.2))
    gradeE x := LinearMap.range (DirectSum.lof R (ℤ × ℤ)
      (fun z => ((k.obj z.2).obj (F.quotient z.1) : Type w)) (x.1, x.1 + x.2))
    isInternal_D := hint
    isInternal_E := hint
    map_i x := by
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      erw [ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearEquiv.coe_coe,
        DirectSum.lequivCongrLeft_lof (R := R)
          (M := fun z : ℤ × ℤ => ((k.obj z.2).obj (F.stage.obj z.1) : Type w))
          (e := ⟨fun x => (x.1 + 1, x.2), fun x => (x.1 - 1, x.2),
            fun _ => by simp only [add_sub_cancel_right, Prod.mk.eta],
            fun _ => by simp only [sub_add_cancel, Prod.mk.eta]⟩)
          (k := (x.1 + 1, x.1 + x.2))
          (by simp only [Equiv.symm_mk, Equiv.coe_fn_mk, add_sub_cancel_right]) z _ rfl,
        DirectSum.lmap_lof]
      exact hlof (Prod.ext (by simp only [Int.reduceNeg, Prod.fst_add])
        (by simp only [Int.reduceNeg, Prod.fst_add, Prod.snd_add]; omega)) _
    map_j x := by
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      erw [ModuleCat.hom_ofHom, DirectSum.lmap_lof]
      exact hlof (Prod.ext (by simp only [Prod.fst_add, add_zero])
        (by simp only [Prod.fst_add, add_zero, Prod.snd_add])) _
    map_k x := by
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      erw [ModuleCat.hom_ofHom, LinearMap.comp_apply, DirectSum.lmap_lof, LinearEquiv.coe_coe,
        DirectSum.lequivCongrLeft_symm_lof]
      exact hlof (Prod.ext
        (by simp only [Equiv.symm_mk, Equiv.coe_fn_mk, Int.reduceNeg, Prod.fst_add]; omega)
        (by
          simp only [Equiv.symm_mk, Equiv.coe_fn_mk, Int.reduceNeg, Prod.fst_add, Prod.snd_add,
            add_zero]
          omega)) _ }

/-- The bigrading `E^{n+1}_{s,t}` of the page `E^{n+1}` of the Atiyah–Hirzebruch spectral sequence
(the couple `C^{(n+1)}`), induced from `standardBigrading` by `ExactCouple.Bigrading.derived`:
`deg i = (1, -1)`, `deg j = (-n, n)`, `deg k = (-1, 0)`, so `d^{n+1} = jk` has bidegree
`(-(n+1), n)`. Page `r` of `atiyahHirzebruch` is `((F.exactCouple k).iterDerived (r - 1)).E`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Ch. VIII §1, p. 389,
unnumbered prose (continues past p. 389).
Catalogue: ht-con-atiyah-hirzebruch-spectral-sequence-4. -/
def pageBigrading (F : CWFiltration E) (k : HomologyTheory A R) : (n : ℕ) →
    ((F.exactCouple k).iterDerived n).Bigrading (1, -1) (-(n : ℤ), (n : ℤ)) (-1, 0)
  | 0 => (F.standardBigrading k).congrDeg rfl (by simp only [CharP.cast_eq_zero, neg_zero]) rfl
  | n + 1 => (F.pageBigrading k n).derived.congrDeg rfl
      (Prod.ext
        (by
          simp only [Int.reduceNeg, Prod.mk_sub_mk, sub_neg_eq_add, Nat.cast_add, Nat.cast_one,
            neg_add_rev]
          omega)
        (by
          simp only [Int.reduceNeg, Prod.mk_sub_mk, sub_neg_eq_add, Nat.cast_add,
            Nat.cast_one])) rfl

end CWFiltration

end CoordinateFree.Spectrum

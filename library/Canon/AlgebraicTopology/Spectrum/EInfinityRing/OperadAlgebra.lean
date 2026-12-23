import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse
import Canon.AlgebraicTopology.SimplicialObject.Bar
import Mathlib.Topology.Category.TopCat.Basic

universe u v w

open CategoryTheory Opposite OnePoint Topology
noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "ℒ(" n ")" => LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

def LinearIsometrySpace.permRight {n : ℕ} (f : ℒ(n)) (σ : Equiv.Perm (Fin n)) : ℒ(n) :=
  ⟨f.toLinearIsometry.comp (LinearIsometryEquiv.piLpCongrLeft 2 ℝ U σ).toLinearIsometry⟩

variable (U) in
structure SigmaObjectOverL where
  ops : ℕ → Type w
  [top : ∀ n, TopologicalSpace (ops n)]
  act : ∀ {n : ℕ}, ops n → Equiv.Perm (Fin n) → ops n
  act_one : ∀ {n : ℕ} (c : ops n), act c 1 = c
  act_mul : ∀ {n : ℕ} (c : ops n) (σ τ : Equiv.Perm (Fin n)), act c (σ * τ) = act (act c σ) τ
  continuous_act : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)), Continuous fun c : ops n => act c σ
  aug : ∀ n, C(ops n, ℒ(n))
  aug_act : ∀ {n : ℕ} (c : ops n) σ, aug n (act c σ) = (aug n c).permRight σ

attribute [instance] SigmaObjectOverL.top

def IndexingSet.piLevel {n : ℕ} (V : Fin n → 𝕌) :
    (IndexingSet.univ : IndexingSet (PiLp 2 fun _ : Fin n => U)) :=
  have : ∀ i, FiniteDimensional ℝ (V i).1 := fun i => (V i).2
  let ι : (∀ i, ↥(V i).1) →ₗ[ℝ] PiLp 2 fun _ : Fin n => U :=
    (WithLp.linearEquiv 2 ℝ (Fin n → U)).symm.toLinearMap ∘ₗ
      LinearMap.pi fun i => (V i).1.subtype ∘ₗ LinearMap.proj i
  ⟨LinearMap.range ι, (inferInstance : FiniteDimensional ℝ (LinearMap.range ι))⟩

abbrev IndexingSet.imageLevel {n : ℕ} (f : ℒ(n)) (V : Fin n → 𝕌) : 𝕌 :=
  IndexingSet.mapIsometry f.toLinearIsometry (IndexingSet.piLevel V)

structure SmashPowerMap {n : ℕ} (f : ℒ(n)) (X Y : Prespectrum.{u, v} 𝕌) where
  map : ∀ (V : Fin n → 𝕌) (W : 𝕌), W.1 = (IndexingSet.imageLevel f V).1 →
    C(∀ i, X.space (V i), Y.space W)
  map_base : ∀ V W h (x : ∀ i, X.space (V i)) i, x i = X.base (V i) → map V W h x = Y.base W
  map_structureMap : ∀ (V V' : Fin n → 𝕌) (hV : ∀ i, (V i).1 ≤ (V' i).1) (W W' : 𝕌) h h'
    (hW : W.1 ≤ W'.1) (x : ∀ i, X.space (V i)) (a : ∀ i, ↥((V' i).1 ⊓ (V i).1ᗮ))
    (b : ↥(W'.1 ⊓ W.1ᗮ)), (b : U) = f (WithLp.toLp 2 fun i => (a i : U)) →
    map V' W' h' (fun i => X.structureMap _ _ (hV i) (x i, OnePoint.some (a i))) =
      Y.structureMap W W' hW (map V W h x, OnePoint.some b)

def SmashPowerMap.reindex {n : ℕ} {f f' : ℒ(n)} (σ : Equiv.Perm (Fin n))
    (hf : f' = f.permRight σ) {X Y : Prespectrum.{u, v} 𝕌} (g : SmashPowerMap f X Y) :
    SmashPowerMap f' X Y :=
  have lev : ∀ V : Fin n → 𝕌,
      (IndexingSet.imageLevel f' V).1 = (IndexingSet.imageLevel f (V ∘ σ.symm)).1 := fun V => by
    subst hf
    have key : (IndexingSet.piLevel V).1.map
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ U σ).toLinearIsometry.toLinearMap =
          (IndexingSet.piLevel (V ∘ σ.symm)).1 := by
      ext y
      simp only [IndexingSet.piLevel, Submodule.mem_map, LinearMap.mem_range]
      constructor
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨fun j => z (σ.symm j), PiLp.ext fun j => rfl⟩
      · rintro ⟨z, rfl⟩
        refine ⟨_, ⟨fun i => ⟨(z (σ i) : U), ?_⟩, rfl⟩, PiLp.ext fun j => ?_⟩
        · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using (z (σ i)).2
        · change ((z (σ (σ.symm j)) : U)) = (z j : U)
          rw [Equiv.apply_symm_apply]
    change (IndexingSet.piLevel V).1.map (f.toLinearIsometry.toLinearMap ∘ₗ
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ U σ).toLinearIsometry.toLinearMap) = _
    rw [Submodule.map_comp, key]
  { map V W h := (g.map (V ∘ σ.symm) W (h.trans (lev V))).comp
      ⟨fun x j => x (σ.symm j), continuous_pi fun j => continuous_apply _⟩
    map_base V W h x i hx := g.map_base _ W _ _ (σ i) (by
      change x (σ.symm (σ i)) = X.base (V (σ.symm (σ i)))
      rw [Equiv.symm_apply_apply]
      exact hx)
    map_structureMap V V' hV W W' h h' hW x a b hb :=
      g.map_structureMap (V ∘ σ.symm) (V' ∘ σ.symm) (fun j => hV (σ.symm j)) W W' _ _ hW
        (fun j => x (σ.symm j)) (fun j => a (σ.symm j)) b (by subst hf; exact hb) }

structure TwistedSmashPowerHom {T : Type*} [TopologicalSpace T] {n : ℕ} (ξ : C(T, ℒ(n)))
    (X Y : Prespectrum.{u, v} 𝕌) where
  hom : ∀ t, SmashPowerMap (ξ t) X Y
  continuous_thom : ∀ (K : Set T), IsCompact K → ∀ (V : Fin n → 𝕌) (W : 𝕌)
    (hK : ∀ t ∈ K, (IndexingSet.imageLevel (ξ t) V).1 ≤ W.1),
    Continuous fun q : OnePoint {p : T × W.1 // p.1 ∈ K ∧
        (p.2 : U) ∈ (IndexingSet.imageLevel (ξ p.1) V).1ᗮ} × (∀ i, X.space (V i)) =>
      q.1.elim (Y.base W) fun p => Y.structureMap (IndexingSet.imageLevel (ξ p.1.1) V) W
        (hK _ p.2.1) ((hom p.1.1).map V _ rfl q.2, OnePoint.some ⟨p.1.2, p.1.2.2, p.2.2⟩)

def TwistedSmashPowerHom.reindex {T T' : Type*} [TopologicalSpace T] [TopologicalSpace T']
    {n : ℕ} {ξ : C(T, ℒ(n))} {ξ' : C(T', ℒ(n))} (φ : T' ≃ₜ T) (σ : Equiv.Perm (Fin n))
    (hξ : ∀ t, ξ' t = (ξ (φ t)).permRight σ) {X Y : Prespectrum.{u, v} 𝕌}
    (g : TwistedSmashPowerHom ξ X Y) : TwistedSmashPowerHom ξ' X Y where
  hom t := (g.hom (φ t)).reindex σ (hξ t)
  continuous_thom K hK V W hKW := by
    have lev : ∀ t, (IndexingSet.imageLevel (ξ' t) V).1 =
        (IndexingSet.imageLevel (ξ (φ t)) (V ∘ σ.symm)).1 := fun t => by
      rw [hξ t]
      have key : (IndexingSet.piLevel V).1.map
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ U σ).toLinearIsometry.toLinearMap =
            (IndexingSet.piLevel (V ∘ σ.symm)).1 := by
        ext y
        simp only [IndexingSet.piLevel, Submodule.mem_map, LinearMap.mem_range]
        constructor
        · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
          exact ⟨fun j => z (σ.symm j), PiLp.ext fun j => rfl⟩
        · rintro ⟨z, rfl⟩
          refine ⟨_, ⟨fun i => ⟨(z (σ i) : U), ?_⟩, rfl⟩, PiLp.ext fun j => ?_⟩
          · simpa only [Function.comp_apply, Equiv.symm_apply_apply] using (z (σ i)).2
          · change ((z (σ (σ.symm j)) : U)) = (z j : U)
            rw [Equiv.apply_symm_apply]
      change (IndexingSet.piLevel V).1.map ((ξ (φ t)).toLinearIsometry.toLinearMap ∘ₗ
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ U σ).toLinearIsometry.toLinearMap) = _
      rw [Submodule.map_comp, key]
    have hK' : ∀ t ∈ φ '' K, (IndexingSet.imageLevel (ξ t) (V ∘ σ.symm)).1 ≤ W.1 := by
      rintro _ ⟨t, ht, rfl⟩
      rw [← lev t]
      exact hKW t ht
    let e : {p : T' × W.1 // p.1 ∈ K ∧ (p.2 : U) ∈ (IndexingSet.imageLevel (ξ' p.1) V).1ᗮ} ≃ₜ
        {p : T × W.1 // p.1 ∈ φ '' K ∧
          (p.2 : U) ∈ (IndexingSet.imageLevel (ξ p.1) (V ∘ σ.symm)).1ᗮ} :=
      (φ.prodCongr (Homeomorph.refl _)).subtype fun p => by
        change _ ↔ φ p.1 ∈ φ '' K ∧
          (p.2 : U) ∈ (IndexingSet.imageLevel (ξ (φ p.1)) (V ∘ σ.symm)).1ᗮ
        rw [← lev p.1, φ.injective.mem_set_image]
    refine ((g.continuous_thom _ (hK.image φ.continuous) (V ∘ σ.symm) W hK').comp
      ((e.onePointCongr.continuous.comp continuous_fst).prodMk
        (continuous_pi fun j => (continuous_apply (σ.symm j)).comp continuous_snd))).congr ?_
    rintro ⟨q, x⟩
    induction q using OnePoint.rec with
    | infty => rfl
    | coe p =>
      have key : ∀ (A B : 𝕌) (_ : A = B) hA hB hmA hmB (a : ↥(W.1 ⊓ A.1ᗮ))
          (b : ↥(W.1 ⊓ B.1ᗮ)), (a : U) = b →
          Y.structureMap A W hA ((g.hom (φ p.1.1)).map (V ∘ σ.symm) A hmA
            (fun j => x (σ.symm j)), OnePoint.some a) =
          Y.structureMap B W hB ((g.hom (φ p.1.1)).map (V ∘ σ.symm) B hmB
            (fun j => x (σ.symm j)), OnePoint.some b) := by
        rintro A _ rfl _ _ _ _ a b hab
        obtain rfl : a = b := Subtype.ext hab
        rfl
      exact key _ _ (Subtype.ext (lev p.1.1).symm) _ _ _ _ _ _ rfl

structure TwistedSmashPower {T : Type*} [TopologicalSpace T] {n : ℕ} (ξ : C(T, ℒ(n)))
    (X : Spectrum.{u, v} 𝕌) where
  spectrum : Spectrum.{u, v} 𝕌
  unit : TwistedSmashPowerHom ξ X.obj spectrum.obj
  universal : ∀ (Y : Spectrum.{u, v} 𝕌) (g : TwistedSmashPowerHom ξ X.obj Y.obj),
    ∃! φ : spectrum ⟶ Y, ∀ t V W h x,
      φ.hom.map W ((unit.hom t).map V W h x) = (g.hom t).map V W h x

structure TwistedSmashPower.SigmaAction (C : SigmaObjectOverL.{u, w} U) {n : ℕ}
    {X : Spectrum.{u, v} 𝕌} (P : TwistedSmashPower (C.aug n) X) where
  act : Equiv.Perm (Fin n) → (P.spectrum ⟶ P.spectrum)
  act_unit : ∀ σ (c : C.ops n) V W h h' (x : ∀ i, X.obj.space (V i)),
    (act σ).hom.map W ((P.unit.hom c).map V W h x) =
      (P.unit.hom (C.act c σ)).map (V ∘ σ) W h' fun i => x (σ i)

def TwistedSmashPower.sigmaAction {C : SigmaObjectOverL.{u, w} U} {n : ℕ}
    {X : Spectrum.{u, v} 𝕌} (P : TwistedSmashPower (C.aug n) X) : P.SigmaAction C :=
  let φ : Equiv.Perm (Fin n) → C.ops n ≃ₜ C.ops n := fun σ =>
    { toFun c := C.act c σ
      invFun c := C.act c σ⁻¹
      left_inv c := by
        change C.act (C.act c σ) σ⁻¹ = c
        rw [← C.act_mul, mul_inv_cancel, C.act_one]
      right_inv c := by
        change C.act (C.act c σ⁻¹) σ = c
        rw [← C.act_mul, inv_mul_cancel, C.act_one]
      continuous_toFun := C.continuous_act σ
      continuous_invFun := C.continuous_act σ⁻¹ }
  have hφ : ∀ σ c, C.aug n c = (C.aug n (φ σ c)).permRight σ⁻¹ := fun σ c => by
    change _ = (C.aug n (C.act c σ)).permRight σ⁻¹
    rw [C.aug_act]
    generalize C.aug n c = f
    obtain ⟨f⟩ := f
    simp only [LinearIsometrySpace.permRight, LinearIsometrySpace.mk.injEq]
    ext x
    change f x = f _
    congr 1
    refine PiLp.ext fun j => ?_
    change x j = x (σ (σ.symm j))
    rw [Equiv.apply_symm_apply]
  { act σ := (P.universal P.spectrum (P.unit.reindex (φ σ) σ⁻¹ (hφ σ))).exists.choose
    act_unit σ c V W h _ x :=
      (P.universal P.spectrum (P.unit.reindex (φ σ) σ⁻¹ (hφ σ))).exists.choose_spec c V W h x }

def TwistedSmashPowerHom.IsInvariant {C : SigmaObjectOverL.{u, w} U} {n : ℕ}
    {X Y : Prespectrum.{u, v} 𝕌} (g : TwistedSmashPowerHom (C.aug n) X Y) : Prop :=
  ∀ σ (c : C.ops n) V W h h' (x : ∀ i, X.space (V i)),
    (g.hom (C.act c σ)).map (V ∘ σ) W h' (fun i => x (σ i)) = (g.hom c).map V W h x

/-- The space `E_X[n] = S(X^(n), X)` of `n`-ary operations on a spectrum `X`: a point is a linear
isometry `f : Uⁿ → U` with a map `X^(n) → X` over it. A subset is closed if it is closed in every
map of spectra `T ⋉ X^(n) → X`, that is in every continuous family of operations, with a compact
Hausdorff space `T` of parameters. The source takes all spaces `T` over `ℒ(n)`; its spaces are
compactly generated, so that compact Hausdorff `T` are enough. Here spaces are arbitrary, and a
family over a space with few compact subsets can jump.
See more: Rezk, Notes on the Hopkins–Miller theorem, Proposition 10.5 (pp. 22–23) and §12.1
(p. 27). -/
def Spectrum.EndOperad (X : Spectrum.{u, v} 𝕌) (n : ℕ) : Type (max u v) :=
  Σ f : ℒ(n), SmashPowerMap f X.obj X.obj

instance (X : Spectrum.{u, v} 𝕌) (n : ℕ) : TopologicalSpace (X.EndOperad n) :=
  ⨆ (T : Type (max u v)) (_ : TopologicalSpace T) (_ : CompactSpace T) (_ : T2Space T)
    (h : T → X.EndOperad n) (hc : Continuous fun t => (h t).1)
    (_ : ∃ g : TwistedSmashPowerHom ⟨fun t => (h t).1, hc⟩ X.obj X.obj, ∀ t, g.hom t = (h t).2),
    TopologicalSpace.coinduced h ‹_›

def Spectrum.EndOperad.proj (X : Spectrum.{u, v} 𝕌) (n : ℕ) : C(X.EndOperad n, ℒ(n)) :=
  ⟨Sigma.fst, continuous_iSup_dom.2 fun _ => continuous_iSup_dom.2 fun _ =>
    continuous_iSup_dom.2 fun _ => continuous_iSup_dom.2 fun _ =>
      continuous_iSup_dom.2 fun _ => continuous_iSup_dom.2 fun hc =>
        continuous_iSup_dom.2 fun _ => continuous_coinduced_dom.2 hc⟩

def Spectrum.EndOperad.act {X : Spectrum.{u, v} 𝕌} {n : ℕ} (p : X.EndOperad n)
    (σ : Equiv.Perm (Fin n)) : X.EndOperad n :=
  ⟨p.1.permRight σ, p.2.reindex σ rfl⟩

def Spectrum.EndOperad.one (X : Spectrum.{u, v} 𝕌) : X.EndOperad 1 :=
  let ι : ℒ(1) := ⟨{
    toLinearMap := (LinearMap.proj 0).comp (WithLp.linearEquiv 2 ℝ (Fin 1 → U)).toLinearMap
    norm_map' := fun x => by
      rw [PiLp.norm_eq_of_L2 x, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
      rfl }⟩
  have lev : ∀ V : Fin 1 → 𝕌, (IndexingSet.imageLevel ι V).1 = (V 0).1 := fun V => by
    ext y
    simp only [IndexingSet.piLevel, Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact (z 0).2
    · intro hy
      exact ⟨_, ⟨fun i => ⟨y, Subsingleton.elim 0 i ▸ hy⟩, rfl⟩, rfl⟩
  ⟨ι, { map V W h := (X.obj.structureMap (V 0) W (h.trans (lev V)).ge).comp
          ⟨fun x => (x 0, OnePoint.some 0), (continuous_apply 0).prodMk continuous_const⟩
        map_base V W h x i hx := by
          obtain rfl := Subsingleton.elim i 0
          change X.obj.structureMap (V 0) W _ (x 0, OnePoint.some 0) = _
          rw [hx]
          exact X.obj.structureMap_base _ _ _ _
        map_structureMap V V' hV W W' h h' hW x a b hb := by
          change X.obj.structureMap (V' 0) W' _ (X.obj.structureMap (V 0) (V' 0) (hV 0)
              (x 0, OnePoint.some (a 0)), OnePoint.some 0) =
            X.obj.structureMap W W' hW (X.obj.structureMap (V 0) W _ (x 0, OnePoint.some 0),
              OnePoint.some b)
          rw [X.obj.structureMap_trans, X.obj.structureMap_trans]
          congr 3
          refine Subtype.ext ?_
          change (a 0 : U) + 0 = 0 + (b : U)
          rw [add_zero, zero_add]
          exact hb.symm }⟩

/-- The operations on a spectrum `X` as a `Σ`-object `E_X` over `L`: `Σₙ` permutes the variables of
an `n`-ary operation, and the augmentation is the isometry below it. The composition of operations
is not part of it.
See more: Rezk, Notes on the Hopkins–Miller theorem, §12.1 (p. 27). -/
def Spectrum.endSigmaObject (X : Spectrum.{u, v} 𝕌) : SigmaObjectOverL.{u, max u v} U where
  ops := X.EndOperad
  act p σ := p.act σ
  act_one _ := rfl
  act_mul _ _ _ := rfl
  continuous_act {n} σ := by
    have hperm : Continuous fun f : ℒ(n) => f.permRight σ :=
      continuous_induced_rng.2 (((@ContinuousMap.continuous_precomp _ _ _
        (colimitTopology _) (colimitTopology _) (colimitTopology U)
        (LinearIsometrySpace.toContinuousMap
          ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ U σ).toLinearIsometry⟩)).comp
        (continuous_induced_dom (f := LinearIsometrySpace.toContinuousMap))).congr fun _ => rfl)
    refine continuous_iSup_dom.2 fun T => continuous_iSup_dom.2 fun _ =>
      continuous_iSup_dom.2 fun _ => continuous_iSup_dom.2 fun _ =>
        continuous_iSup_dom.2 fun h => continuous_iSup_dom.2 fun hc =>
          continuous_iSup_dom.2 fun hg => continuous_coinduced_dom.2 ?_
    obtain ⟨g, hg⟩ := hg
    exact continuous_iSup_rng (i := T) <| continuous_iSup_rng (i := ‹_›) <|
      continuous_iSup_rng (i := ‹_›) <| continuous_iSup_rng (i := ‹_›) <|
        continuous_iSup_rng (i := fun t => (h t).act σ) <|
          continuous_iSup_rng (i := hperm.comp hc) <|
            continuous_iSup_rng (i := ⟨g.reindex (Homeomorph.refl T) σ fun _ => rfl,
              fun t => congrArg (SmashPowerMap.reindex σ rfl) (hg t)⟩) continuous_coinduced_rng
  aug := Spectrum.EndOperad.proj X
  aug_act _ _ := rfl

end CoordinateFree

import Canon.AlgebraicTopology.Spectrum.LSpectrum.OperadicSmash
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Closed
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Families
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Maps
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.FunctionObject
import Canon.Lemmas.FoundationalLemmas.Hopkins.PowerEquiv
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Operadic
import Canon.Lemmas.FoundationalLemmas.SAlgebra.CofreeLSpectrum

universe u v

open CategoryTheory Limits unitInterval
noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "ℒ(" n ")" => LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

open IndexingSet (mapIsometry)

variable {𝕃 : LinearIsometriesMonad.{u, v} U}

/-- A map of prespectra carries heterogeneously equal points of equal levels to
heterogeneously equal points. -/
theorem Prespectrum.Hom.map_heq {A : IndexingSet U} {X Y : Prespectrum.{u, v} A}
    (f : Prespectrum.Hom X Y) {W W' : A} (h : W = W') {y : X.space W} {y' : X.space W'}
    (hy : y ≍ y') : f.map W y ≍ f.map W' y' := by
  subst h
  obtain rfl := eq_of_heq hy
  rfl

/-- The point `1 ∈ ℒ(1)` acts on an `𝕃`-spectrum as the identity, `ξ(ι_id x) = x`. -/
theorem LSpectrum.act_one (M : LSpectrum 𝕃) (V : 𝕌) (x : M.A.obj.space V) :
    LSpectrum.act M ⟨LinearIsometry.id⟩ V x ≍ x := by
  refine (Prespectrum.Hom.map_heq M.a.hom
    (show mapIsometry (LinearIsometry.id : U →ₗᵢ[ℝ] U) V = V from Subtype.ext (Submodule.map_id _))
    (𝕃.η_eq M.A V x).symm).trans (heq_of_eq ?_)
  exact congrArg (fun φ => φ.hom.map V x) M.unit

/-- Maps of `𝕃`-spectra commute with the action of `ℒ(1)`. -/
theorem LSpectrum.Hom.map_act {M M' : LSpectrum 𝕃} (φ : M ⟶ M') (k : LinearIsometrySpace U U)
    (V : 𝕌) (y : M.A.obj.space V) :
    φ.f.hom.map _ (LSpectrum.act M k V y) = LSpectrum.act M' k V (φ.f.hom.map V y) :=
  (congrArg (fun ψ : _ ⟶ M'.A => ψ.hom.map (mapIsometry k.toLinearIsometry V)
    (((𝕃.ι M.A).hom k).map V y)) φ.h).symm.trans (congrArg (M'.a.hom.map _) (𝕃.map_ι φ.f k V y))

/-- The action `x ↦ ξ(ι_t x)` of `t ∈ ℒ(1)` as a map of spectra `M → t*M`. -/
def LSpectrum.actHom (M : LSpectrum 𝕃) (t : LinearIsometrySpace U U) :
    M.A ⟶ (Spectrum.pullback t.toLinearIsometry).obj M.A :=
  ObjectProperty.homMk ((𝕃.ι M.A).hom t ≫ ((Spectrum.pullback t.toLinearIsometry).map M.a).hom)

/-- A map `ℒ(1) ⋉ X → Y` followed by a map of spectra `Y → Z`. -/
def TwistedHom.compSpectrumHom {X : Prespectrum.{u, v} 𝕌} {Y Z : Spectrum.{u, v} 𝕌}
    (g : TwistedHom (ContinuousMap.id (LinearIsometrySpace U U)) X Y.obj) (φ : Y ⟶ Z) :
    TwistedHom (ContinuousMap.id (LinearIsometrySpace U U)) X Z.obj where
  hom t := g.hom t ≫ ((Spectrum.pullback t.toLinearIsometry).map φ).hom
  continuous_thom K hK V W hKV := by
    refine ((φ.hom.map W).continuous.comp (g.continuous_thom K hK V W hKV)).congr fun q => ?_
    obtain ⟨q, x⟩ := q
    induction q using OnePoint.rec with
    | infty => exact φ.hom.map_base W
    | coe p => exact φ.hom.map_structureMap _ W _ _

/-- Two maps out of `𝕃X` agreeing on every `ι_t x` are equal. -/
theorem LinearIsometriesMonad.hom_ext_ι {X Y : Spectrum.{u, v} 𝕌} {φ ψ : 𝕃.toMonad.obj X ⟶ Y}
    (h : ∀ t V x, φ.hom.map _ (((𝕃.ι X).hom t).map V x) =
      ψ.hom.map _ (((𝕃.ι X).hom t).map V x)) : φ = ψ := by
  obtain ⟨χ, -, hu⟩ := 𝕃.universal X Y ((𝕃.ι X).compSpectrumHom ψ)
  exact (hu φ fun t V => ContinuousMap.ext (h t V)).trans (hu ψ fun _ _ => rfl).symm

/-- A property of the points of `M_{V₀} × N_{V₁}` over all `V` holds as soon as it holds
at `![V₁, V₂]` on `Fin.cons a (Fin.cons b _)`. -/
theorem LSpectrum.forall_levels_two {M N : LSpectrum 𝕃}
    {p : ∀ V : Fin 2 → 𝕌, (∀ i, (![M, N] i).A.obj.space (V i)) → Prop}
    (h : ∀ (V₁ V₂ : 𝕌) (a : M.A.obj.space V₁) (b : N.A.obj.space V₂),
      p ![V₁, V₂] (Fin.cons a (Fin.cons b finZeroElim))) : ∀ V x, p V x := by
  intro V x
  obtain ⟨V₁, V₂, rfl⟩ : ∃ V₁ V₂, V = ![V₁, V₂] :=
    ⟨V 0, V 1, funext fun i => by fin_cases i <;> rfl⟩
  have hx : x = Fin.cons (x 0) (Fin.cons (x 1) finZeroElim) := funext fun i => by
    fin_cases i <;> rfl
  rw [hx]
  exact h V₁ V₂ (x 0) (x 1)

theorem IndexingSet.imageLevel_comp (t : LinearIsometrySpace U U) (g : ℒ(2)) (V : Fin 2 → 𝕌)
    (W : 𝕌) (hW : W.1 = (IndexingSet.imageLevel g V).1) :
    (mapIsometry t.toLinearIsometry W).1 =
      (IndexingSet.imageLevel ⟨t.toLinearIsometry.comp g.toLinearIsometry⟩ V).1 := by
  change W.1.map _ = (IndexingSet.piLevel V).1.map _
  rw [hW, ← Submodule.map_comp]
  rfl

/-- `𝕃Sⁿ` is free on `Sⁿ`: there is `η : Sⁿ → 𝕃Sⁿ` such that every map of spectra `Sⁿ → M` to an
`𝕃`-spectrum is `g ∘ η` for a unique map of `𝕃`-spectra `g : 𝕃Sⁿ → M`. -/
theorem LSpectrum.freeSphere_isFree {n : ℤ} (S : IntSphereSpectrum.{u, v} 𝕌 n) :
    ∃ η : S.spectrum ⟶ (LSpectrum.freeSphere 𝕃 S).A, ∀ (M : LSpectrum 𝕃) (f : S.spectrum ⟶ M.A),
      ∃! g : LSpectrum.freeSphere 𝕃 S ⟶ M, η ≫ g.f = f :=
  ⟨𝕃.toMonad.adj.unit.app S.spectrum, fun _ f =>
    ⟨(𝕃.toMonad.adj.homEquiv _ _).symm f, (𝕃.toMonad.adj.homEquiv _ _).apply_symm_apply f,
      fun _ hg => (𝕃.toMonad.adj.homEquiv _ _).eq_symm_apply.2 hg⟩⟩

/-- `𝕃S⁰ = ℒ(1) ⋉ S⁰` is the free `𝕃`-spectrum on the sphere `S`, by `ι_id : S → 𝕃S⁰` for the point
`1 ∈ ℒ(1)`: maps of `𝕃`-spectra `𝕃S⁰ → M` are the maps of spectra `S → M`. -/
theorem LSpectrum.freeSphere_zero (S : ZeroSphereSpectrum.{u, v} 𝕌) :
    ∃ η : S.spectrum ⟶ (LSpectrum.freeSphere 𝕃 S).A,
      (∀ V x, η.hom.map V x ≍ ((𝕃.ι S.spectrum).hom ⟨LinearIsometry.id⟩).map V x) ∧
      ∀ (M : LSpectrum 𝕃) (f : S.spectrum ⟶ M.A),
        ∃! g : LSpectrum.freeSphere 𝕃 S ⟶ M, η ≫ g.f = f := by
  have hu : 𝕃.toMonad.adj.unit.app S.spectrum = 𝕃.toMonad.η.app S.spectrum := by
    rfl
  refine ⟨𝕃.toMonad.η.app S.spectrum, fun V x => 𝕃.η_eq S.spectrum V x, fun M f => ?_⟩
  rw [← hu]
  exact ⟨(𝕃.toMonad.adj.homEquiv _ _).symm f, (𝕃.toMonad.adj.homEquiv _ _).apply_symm_apply f,
    fun _ hg => (𝕃.toMonad.adj.homEquiv _ _).eq_symm_apply.2 hg⟩

/-- Two maps out of `M'`, obtained from `M` by attaching cells, that agree on `M` and on every cell
are equal. -/
theorem LSpectrum.CellAttachment.hom_ext {M M' : LSpectrum 𝕃} {i : M ⟶ M'}
    (A : LSpectrum.CellAttachment i) {Y : LSpectrum 𝕃} {φ ψ : M' ⟶ Y} (h₁ : i ≫ φ = i ≫ ψ)
    (h₂ : ∀ j, A.cell j ≫ φ = A.cell j ≫ ψ) : φ = ψ :=
  HomotopicalAlgebra.AttachCells.hom_ext A h₁ h₂

/-- Degenerate case: attaching the empty family of cells is an isomorphism `M ≅ M'`. -/
theorem LSpectrum.CellAttachment.isIso_of_isEmpty {M M' : LSpectrum 𝕃} {i : M ⟶ M'}
    (A : LSpectrum.CellAttachment i) [IsEmpty A.ι] : IsIso i := by
  have h₁ : IsInitial A.cofan₁.pt := IsInitial.ofUniqueHom
    (fun _ => Cofan.IsColimit.desc A.isColimit₁ isEmptyElim)
    fun _ _ => Cofan.IsColimit.hom_ext A.isColimit₁ _ _ isEmptyElim
  have h₂ : IsInitial A.cofan₂.pt := IsInitial.ofUniqueHom
    (fun _ => Cofan.IsColimit.desc A.isColimit₂ isEmptyElim)
    fun _ _ => Cofan.IsColimit.hom_ext A.isColimit₂ _ _ isEmptyElim
  let r := A.isPushout.desc (𝟙 M) (h₂.to M) (h₁.hom_ext _ _)
  have hr : i ≫ r = 𝟙 M := A.isPushout.inl_desc _ _ _
  exact ⟨r, hr, A.hom_ext (by rw [← Category.assoc, hr, Category.id_comp, Category.comp_id])
    isEmptyElim⟩

/-- Degenerate case: a cell `𝕃`-spectrum with no cells is `*`: any two maps out of it agree. -/
theorem CellLSpectrum.hom_ext_of_isEmpty {X M : LSpectrum 𝕃} {hX : IsInitial X}
    (c : CellLSpectrum hX M) [IsEmpty c.Cells] {Y : LSpectrum 𝕃} (φ ψ : M ⟶ Y) : φ = ψ :=
  c.hom_ext (hX.hom_ext _ _) isEmptyElim

/-- Attaching no cells to an initial `𝕃`-spectrum `X` (`i = 1_X`). -/
def LSpectrum.CellAttachment.ofIsInitial {X : LSpectrum 𝕃} (hX : IsInitial X) :
    LSpectrum.CellAttachment (𝟙 X) where
  ι := PEmpty
  π := isEmptyElim
  cofan₁ := Cofan.mk X isEmptyElim
  cofan₂ := Cofan.mk X isEmptyElim
  isColimit₁ := Cofan.IsColimit.mk _ (fun s => hX.to s.pt) (fun _ i => isEmptyElim i)
    fun _ _ _ => hX.hom_ext _ _
  isColimit₂ := Cofan.IsColimit.mk _ (fun s => hX.to s.pt) (fun _ i => isEmptyElim i)
    fun _ _ _ => hX.hom_ext _ _
  m := 𝟙 X
  hm i := isEmptyElim i
  g₁ := 𝟙 X
  g₂ := 𝟙 X
  isPushout := IsPushout.id_vert (𝟙 X)

/-- The cell `𝕃`-spectrum `X = *` with no cells, every stage `X`. -/
def CellLSpectrum.ofIsInitial {X : LSpectrum 𝕃} (hX : IsInitial X) : CellLSpectrum hX X where
  F := (Functor.const ℕ).obj X
  isoBot := Iso.refl X
  incl := 𝟙 _
  isColimit :=
    { desc := fun s => s.ι.app 0
      fac := fun _ _ => hX.hom_ext _ _
      uniq := fun _ _ _ => hX.hom_ext _ _ }
  fac := hX.hom_ext _ _
  attachCells _ _ := LSpectrum.CellAttachment.ofIsInitial hX

instance {X : LSpectrum 𝕃} (hX : IsInitial X) : IsEmpty (CellLSpectrum.ofIsInitial hX).Cells :=
  ⟨fun γ => (γ.k : PEmpty).elim⟩

/-- A cell attached at stage `0` is attached to `*`. -/
theorem CellLSpectrum.exists_factor_of_j_eq_zero {X M : LSpectrum 𝕃} {hX : IsInitial X}
    (c : CellLSpectrum hX M) (γ : c.Cells) (h0 : γ.j = 0) :
    ∃ a : 𝕃.toMonad.free.obj γ.i.2.1.spectrum ⟶ X, a ≫ hX.to (c.F.obj γ.j) =
      (c.attachCells γ.j γ.hj).cofan₁.inj γ.k ≫ (c.attachCells γ.j γ.hj).g₁ := by
  obtain ⟨j, hj, k⟩ := γ
  obtain rfl : j = 0 := h0
  let y : 𝕃.toMonad.free.obj ((c.attachCells 0 hj).π k).2.1.spectrum ⟶ c.F.obj 0 :=
    (c.attachCells 0 hj).cofan₁.inj k ≫ (c.attachCells 0 hj).g₁
  have h2 : (c.isoBot.hom ≫ hX.to (c.F.obj 0) : c.F.obj 0 ⟶ c.F.obj 0) = 𝟙 (c.F.obj 0) :=
    (IsInitial.ofIso hX c.isoBot.symm).hom_ext _ _
  exact ⟨y ≫ c.isoBot.hom,
    (Category.assoc y _ _).trans ((congrArg (y ≫ ·) h2).trans (Category.comp_id y))⟩

/-- In a CW `𝕃`-spectrum, a cell of dimension at most that of every earlier cell is attached to
`*`: its attaching map factors through a cell `𝕃`-spectrum with no cells. -/
theorem CellLSpectrum.IsCW.exists_factor_of_le {X M : LSpectrum 𝕃} {hX : IsInitial X}
    {c : CellLSpectrum hX M} (hc : c.IsCW) (γ : c.Cells)
    (hγ : ∀ γ' : c.Cells, γ'.j < γ.j → γ.i.1 ≤ γ'.i.1) :
    ∃ (K : LSpectrum 𝕃) (cK : CellLSpectrum hX K) (κ : K ⟶ c.F.obj γ.j), IsEmpty cK.Cells ∧
      ∃ a : 𝕃.toMonad.free.obj γ.i.2.1.spectrum ⟶ K,
        a ≫ κ = (c.attachCells γ.j γ.hj).cofan₁.inj γ.k ≫ (c.attachCells γ.j γ.hj).g₁ := by
  obtain ⟨K, cK, κ, e, he, hlt, hcell, ha⟩ := hc γ
  refine ⟨K, cK, κ, ⟨fun δ => ?_⟩, ha⟩
  obtain ⟨h, -⟩ := hcell δ
  have h1 := hγ (e δ) (Order.succ_le_iff.1 h)
  rw [he δ] at h1
  exact absurd (hlt δ) (not_lt.2 h1)

/-- Non-instance: a cell `γ` attached at stage `1`, of dimension at most that of every cell
attached at stage `0`, along a map that does not factor through any cell `𝕃`-spectrum with no
cells (a non-null attaching map), makes a cell `𝕃`-spectrum that is not CW. -/
theorem CellLSpectrum.not_isCW_of_attach {X M : LSpectrum 𝕃} {hX : IsInitial X}
    {c : CellLSpectrum hX M} (γ : c.Cells) (hγ : γ.j = 1)
    (hdim : ∀ γ' : c.Cells, γ'.j = 0 → γ.i.1 ≤ γ'.i.1)
    (hess : ∀ (K : LSpectrum 𝕃) (cK : CellLSpectrum hX K) (κ : K ⟶ c.F.obj γ.j),
      IsEmpty cK.Cells → ¬∃ a : 𝕃.toMonad.free.obj γ.i.2.1.spectrum ⟶ K,
        a ≫ κ = (c.attachCells γ.j γ.hj).cofan₁.inj γ.k ≫ (c.attachCells γ.j γ.hj).g₁) :
    ¬c.IsCW := fun hc => by
  obtain ⟨K, cK, κ, hK, ha⟩ := hc.exists_factor_of_le γ fun γ' h => hdim γ' (by omega)
  exact hess K cK κ hK ha

theorem CellLSpectrum.isCW_of_attach_lower {X M : LSpectrum 𝕃} {hX : IsInitial X}
    (c : CellLSpectrum hX M)
    (h : ∀ γ : c.Cells, 0 < γ.j → ∃ (K : LSpectrum 𝕃) (cK : CellLSpectrum hX K) (δ : cK.Cells)
      (κ : K ⟶ c.F.obj γ.j) (γ₀ : c.Cells) (he : γ₀.i = δ.i)
      (hlt : Order.succ γ₀.j ≤ γ.j), (∀ δ' : cK.Cells, δ' = δ) ∧ δ.i.1 < γ.i.1 ∧
      δ.ι ≫ κ = eqToHom (congrArg (fun a => 𝕃.toMonad.free.obj a.2.2.spectrum) he.symm) ≫
        (c.attachCells γ₀.j γ₀.hj).cell γ₀.k ≫ c.F.map (homOfLE hlt) ∧
      ∃ a : 𝕃.toMonad.free.obj γ.i.2.1.spectrum ⟶ K,
        a ≫ κ = (c.attachCells γ.j γ.hj).cofan₁.inj γ.k ≫ (c.attachCells γ.j γ.hj).g₁) :
    c.IsCW := by
  intro γ
  rcases Nat.eq_zero_or_pos γ.j with h0 | hpos
  · obtain ⟨a, ha⟩ := c.exists_factor_of_j_eq_zero γ h0
    exact ⟨X, CellLSpectrum.ofIsInitial hX, hX.to _, fun δ => isEmptyElim δ,
      fun δ => isEmptyElim δ, fun δ => isEmptyElim δ, fun δ => isEmptyElim δ, a, ha⟩
  · obtain ⟨K, cK, δ, κ, γ₀, he, hlt, hδ, hdim, hcell, ha⟩ := h γ hpos
    refine ⟨K, cK, κ, fun _ => γ₀, fun δ' => (hδ δ').symm ▸ he, fun δ' => (hδ δ').symm ▸ hdim,
      fun δ' => ?_, ha⟩
    obtain rfl := hδ δ'
    exact ⟨hlt, hcell⟩

/-- The spectrum all of whose spaces are points. -/
def LSpectrum.pointSpectrum (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] :
    Spectrum.{u, v} (IndexingSet.univ : IndexingSet U) :=
  ⟨{ space := fun _ => PUnit
     base := fun _ => PUnit.unit
     structureMap := fun _ _ _ => ContinuousMap.const _ PUnit.unit
     structureMap_base := fun _ _ _ _ => rfl
     structureMap_infty := fun _ _ _ _ => rfl
     structureMap_self := fun _ _ => rfl
     structureMap_trans := fun _ _ _ _ _ _ _ _ => rfl }, by
    intro V W h
    have : Subsingleton (ContinuousMap.BasedMap (OnePoint.infty : OnePoint ↥(W.1 ⊓ V.1ᗮ))
        PUnit.unit) :=
      ⟨fun f g => Subtype.ext (ContinuousMap.ext fun _ => rfl)⟩
    exact ⟨continuous_of_const fun _ _ => Subsingleton.elim _ _,
      fun s _ => Subsingleton.set_cases (p := IsOpen) isOpen_empty isOpen_univ _,
      ⟨fun _ _ _ => rfl, fun y => ⟨PUnit.unit, Subsingleton.elim _ _⟩⟩⟩⟩

theorem LSpectrum.hom_ext_pointSpectrum {E : Spectrum.{u, v} 𝕌}
    (f g : E ⟶ LSpectrum.pointSpectrum U) : f = g :=
  ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => rfl))

variable (𝕃) in
/-- The `𝕃`-spectrum all of whose spaces are points. -/
def LSpectrum.point : LSpectrum 𝕃 where
  A := LSpectrum.pointSpectrum U
  a := ObjectProperty.homMk (Prespectrum.constHom _ _)
  unit := LSpectrum.hom_ext_pointSpectrum _ _
  assoc := LSpectrum.hom_ext_pointSpectrum _ _

namespace OperadicSmashDegenerate

open OnePoint

/-- The zero inner-product space `ℝ⁰`. -/
abbrev Z : Type := EuclideanSpace ℝ (Fin 0)

set_option hygiene false in
local notation "𝕌₀" => (IndexingSet.univ : IndexingSet Z)

instance subsingleton_Z : Subsingleton Z :=
  ⟨fun _ _ => PiLp.ext fun i => i.elim0⟩

instance subsingleton_univ : Subsingleton 𝕌₀ :=
  ⟨fun V W => Subtype.ext (Subsingleton.elim V.1 W.1)⟩

instance subsingleton_isometries : Subsingleton (LinearIsometrySpace Z Z) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => congrArg LinearIsometrySpace.mk (LinearIsometry.ext fun _ =>
    Subsingleton.elim _ _)⟩

instance subsingleton_diff (V W : 𝕌₀) : Subsingleton ↥(W.1 ⊓ V.1ᗮ) :=
  ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩

theorem le_univ (V W : 𝕌₀) : V.1 ≤ W.1 :=
  (congrArg Subtype.val (Subsingleton.elim V W)).le

/-- Over `U = 0` every prespectrum is a spectrum: `î_{V,V}` is inverted by evaluation at `0`. -/
theorem isSpectrum (X : Prespectrum.{0, 0} 𝕌₀) : Prespectrum.IsSpectrum X := by
  intro V W h
  obtain rfl : V = W := Subsingleton.elim V W
  let e : X.space V ≃ₜ ContinuousMap.BasedMap (∞ : OnePoint ↥(V.1 ⊓ V.1ᗮ)) (X.base V) :=
    { toFun := X.adjointStructureMap V V h
      invFun := fun φ => φ.1 ((0 : ↥(V.1 ⊓ V.1ᗮ)) : OnePoint _)
      left_inv := fun x => X.structureMap_self V x
      right_inv := fun φ => Subtype.ext (ContinuousMap.ext fun a => by
        induction a using OnePoint.rec with
        | infty => exact (X.structureMap_infty V V h _).trans φ.2.symm
        | coe a =>
          rw [Subsingleton.elim a 0]
          exact X.structureMap_self V _)
      continuous_toFun := (X.structureMap V V h).curry.continuous.subtype_mk _
      continuous_invFun := (continuous_eval_const _).comp continuous_subtype_val }
  exact e.isHomeomorph

/-- `i_{V,W}(−, 0) : X_V → X_W`, the identification of the (equal) levels `V = W = 0`. -/
def shift (X : Prespectrum.{0, 0} 𝕌₀) (V W : 𝕌₀) : C(X.space V, X.space W) :=
  (X.structureMap V W (le_univ V W)).comp
    ((ContinuousMap.id _).prodMk (.const _ (OnePoint.some 0)))

theorem shift_heq (X : Prespectrum.{0, 0} 𝕌₀) (V W : 𝕌₀) (x : X.space V) :
    shift X V W x ≍ x := by
  obtain rfl := Subsingleton.elim V W
  exact heq_of_eq (X.structureMap_self V x)

theorem structureMap_some (X : Prespectrum.{0, 0} 𝕌₀) (V W : 𝕌₀) (h) (x : X.space V)
    (a : ↥(W.1 ⊓ V.1ᗮ)) : X.structureMap V W h (x, OnePoint.some a) = shift X V W x := by
  rw [Subsingleton.elim a 0]
  rfl

theorem map_shift {X Y : Prespectrum.{0, 0} 𝕌₀} (f : X ⟶ Y) (V W : 𝕌₀) (x : X.space V) :
    f.map W (shift X V W x) = shift Y V W (f.map V x) :=
  f.map_structureMap _ _ _ _

theorem eq_of_heq_shift {X : Prespectrum.{0, 0} 𝕌₀} {W : 𝕌₀} {y y' : X.space W}
    (h : y ≍ y') : y = y' :=
  eq_of_heq h

/-- `ι_t : X → t*X`, `x ↦ i(x, 0)`. -/
def iotaHom (X : Prespectrum.{0, 0} 𝕌₀) (t : LinearIsometrySpace Z Z) :
    X ⟶ X.pullback t.toLinearIsometry where
  map V := shift X V _
  map_base V := X.structureMap_base _ _ _ _
  map_structureMap V W h p := by
    obtain ⟨x, a⟩ := p
    induction a using OnePoint.rec with
    | infty =>
      change shift X W _ (X.structureMap V W h (x, ∞)) =
        X.structureMap _ _ _ (shift X V _ x, ∞)
      rw [X.structureMap_infty, X.structureMap_infty]
      exact X.structureMap_base _ _ _ _
    | coe a =>
      change shift X W _ (X.structureMap V W h (x, OnePoint.some a)) =
        X.structureMap _ _ _ (shift X V _ x, OnePoint.some _)
      rw [structureMap_some, structureMap_some]
      exact eq_of_heq (((shift_heq _ _ _ _).trans (shift_heq _ _ _ _)).trans
        ((shift_heq _ _ _ _).trans (shift_heq _ _ _ _)).symm)

/-- The point `1 ∈ ℒ(1)`, the only point over `U = 0`. -/
def one : LinearIsometrySpace Z Z := ⟨LinearIsometry.id⟩

/-- The Thom-space base `{(t, w) : t ∈ K, w ⊥ t(V)}` over `U = 0` has at most one point, so its
one-point compactification is discrete. -/
instance discrete_thom {T : Type} [TopologicalSpace T] [Subsingleton T] (W : 𝕌₀)
    (p : T × W.1 → Prop) : DiscreteTopology (OnePoint {q : T × W.1 // p q}) := by
  have : Subsingleton {q : T × W.1 // p q} :=
    ⟨fun a b => Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
  have : DiscreteTopology {q : T × W.1 // p q} := ⟨Subsingleton.elim _ _⟩
  have : Finite (OnePoint {q : T × W.1 // p q}) := inferInstanceAs (Finite (Option _))
  infer_instance

/-- The universal map `ι : ℒ(1) ⋉ X → X`, `ι_t x = i(x, 0)`. -/
def iota (X : Prespectrum.{0, 0} 𝕌₀) :
    TwistedHom (ContinuousMap.id (LinearIsometrySpace Z Z)) X X where
  hom := iotaHom X
  continuous_thom K _ V W hK := by
    refine continuous_prod_of_discrete_left.2 fun a => ?_
    induction a using OnePoint.rec with
    | infty => exact continuous_const
    | coe p =>
      exact (X.structureMap _ W _).continuous.comp
        (((iotaHom X p.1.1).map V).continuous.prodMk continuous_const)

/-- The map `Y ← X` of spectra corresponding to a map `ℒ(1) ⋉ X → Y` over `U = 0`:
`x ↦ i(g_1 x, 0)`. -/
def desc {X Y : Prespectrum.{0, 0} 𝕌₀}
    (g : TwistedHom (ContinuousMap.id (LinearIsometrySpace Z Z)) X Y) : X ⟶ Y where
  map V := (shift Y _ V).comp ((g.hom one).map V)
  map_base V := by
    change shift Y _ V ((g.hom one).map V (X.base V)) = Y.base V
    rw [(g.hom one).map_base]
    exact Y.structureMap_base _ _ _ _
  map_structureMap V W h p := by
    obtain ⟨x, a⟩ := p
    change shift Y _ W ((g.hom one).map W (X.structureMap V W h (x, a))) =
      Y.structureMap V W h (shift Y _ V ((g.hom one).map V x), a)
    rw [(g.hom one).map_structureMap]
    induction a using OnePoint.rec with
    | infty =>
      change shift Y _ W (Y.structureMap _ _ _ (_, ∞)) = _
      rw [Y.structureMap_infty, Y.structureMap_infty]
      exact Y.structureMap_base _ _ _ _
    | coe a =>
      change shift Y _ W (Y.structureMap _ _ _ (_, OnePoint.some _)) = _
      rw [structureMap_some, structureMap_some]
      exact eq_of_heq (((shift_heq _ _ _ _).trans (shift_heq _ _ _ _)).trans
        ((shift_heq _ _ _ _).trans (shift_heq _ _ _ _)).symm)

/-- Degenerate witness: the monad `𝕃` over the zero universe `U = 0`, where `ℒ(1)` is a point and
`𝕃X = ℒ(1) ⋉ X = X` (the identity monad, `ι_t x = i(x, 0)`). -/
def lMonad : LinearIsometriesMonad.{0, 0} Z where
  toMonad := Monad.id _
  ι X := iota X.obj
  universal X Y g := by
    refine ⟨ObjectProperty.homMk (desc g), fun t V => ?_, fun ψ hψ => ?_⟩
    · obtain rfl := Subsingleton.elim t one
      refine ContinuousMap.ext fun x => ?_
      change shift Y.obj _ _ ((g.hom one).map _ (shift X.obj V _ x)) = (g.hom one).map V x
      rw [map_shift]
      exact eq_of_heq (((shift_heq _ _ _ _).trans (shift_heq _ _ _ _)).trans
        (Prespectrum.Hom.map_heq (g.hom one) rfl HEq.rfl))
    · refine ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V =>
        ContinuousMap.ext fun x => ?_))
      have key := congrArg (fun φ : C(_, _) => φ x) (hψ one V)
      change ψ.hom.map _ (shift X.obj V _ x) = (g.hom one).map V x at key
      change ψ.hom.map V x = shift Y.obj _ V ((g.hom one).map V x)
      refine eq_of_heq ((Prespectrum.Hom.map_heq ψ.hom (Subsingleton.elim _ _)
        (shift_heq _ _ _ x).symm).trans ((heq_of_eq key).trans
        (shift_heq Y.obj _ V ((g.hom one).map V x)).symm))
  map_ι f g V x := map_shift f.hom V _ x
  η_eq X V x := (shift_heq _ _ _ _).symm
  μ_eq X g h V x := (shift_heq _ _ _ _).trans ((shift_heq _ _ _ _).trans (shift_heq _ _ _ _).symm)

/-- The prespectrum with every level a point. -/
def ptPre : Prespectrum.{0, 0} 𝕌₀ where
  space _ := PUnit
  base _ := PUnit.unit
  structureMap _ _ _ := ContinuousMap.const _ PUnit.unit
  structureMap_base _ _ _ _ := rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl

/-- The point spectrum `*` over `U = 0`. -/
def ptSpectrum : Spectrum.{0, 0} 𝕌₀ := ⟨ptPre, isSpectrum ptPre⟩

theorem hom_ext_from_pt {Y : Spectrum.{0, 0} 𝕌₀} (φ ψ : ptSpectrum ⟶ Y) : φ = ψ :=
  ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun _ =>
    (φ.hom.map_base V).trans (ψ.hom.map_base V).symm))

theorem hom_ext_to_pt {Y : Spectrum.{0, 0} 𝕌₀} (φ ψ : Y ⟶ ptSpectrum) : φ = ψ :=
  ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => rfl))

/-- The point `𝕃`-spectrum `*` over `U = 0`. -/
def pt : LSpectrum lMonad where
  A := ptSpectrum
  a := 𝟙 _
  unit := hom_ext_from_pt _ _
  assoc := hom_ext_from_pt _ _

theorem algHom_ext_from_pt {Y : LSpectrum lMonad} (φ ψ : pt ⟶ Y) : φ = ψ :=
  Monad.Algebra.Hom.ext (hom_ext_from_pt _ _)

theorem algHom_ext_to_pt {Y : LSpectrum lMonad} (φ ψ : Y ⟶ pt) : φ = ψ :=
  Monad.Algebra.Hom.ext (hom_ext_to_pt _ _)

end OperadicSmashDegenerate

open OperadicSmashDegenerate

/-- The point `𝕃`-spectrum is initial. -/
def OperadicSmashDegenerate.ptIsInitial : IsInitial pt :=
  IsInitial.ofUniqueHom (fun _ => ⟨ObjectProperty.homMk (Prespectrum.constHom _ _),
    hom_ext_from_pt _ _⟩) fun _ _ => algHom_ext_from_pt _ _

/-- Degenerate witness: attaching no cells to `*` over `U = 0` (`i = 1_*`). -/
def cellAttachmentDegenerate : LSpectrum.CellAttachment (𝟙 pt) :=
  LSpectrum.CellAttachment.ofIsInitial ptIsInitial

/-- Degenerate witness: the cell `𝕃`-spectrum `*` over `U = 0`, every stage `*`, no cells. -/
def cellLSpectrumDegenerate : CellLSpectrum ptIsInitial pt :=
  CellLSpectrum.ofIsInitial ptIsInitial

end CoordinateFree

import Canon.AlgebraicTopology.Spectrum.Tame
import Canon.AlgebraicTopology.Spectrum.LEC
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

universe u u' v

open CategoryTheory
open OnePoint Topology

namespace CoordinateFree

variable {U : Type u}
  [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {U' : Type u'}
  [NormedAddCommGroup U']
  [InnerProductSpace ℝ U']

/-- Equal maps `φ = ψ` of prespectra are homotopic, by the homotopy constant in time. -/
def Prespectrum.homotopyOfEq {B : IndexingSet U} {P Q : Prespectrum.{u, v} B}
    {φ ψ : P ⟶ Q} (heq : φ = ψ) :
    Prespectrum.Homotopy φ ψ := by
  subst heq
  exact
    { map := fun L => (φ.map L).comp ⟨Prod.snd, continuous_snd⟩
      map_base := fun L _ => φ.map_base L
      map_structureMap := fun L L' hL _ z => φ.map_structureMap L L' hL z
      map_zero := fun _ _ => rfl
      map_one := fun _ _ => rfl }

/-- If the universe is zero-dimensional, then every prespectrum is Σ-cofibrant, since its only
structure map `K_0 ∧ S⁰ → K_0` is a homeomorphism. -/
theorem Prespectrum.isSigmaCofibrant_of_subsingleton
    [Subsingleton U] (K : Prespectrum.{u, v} (IndexingSet.univ : IndexingSet U)) :
    K.IsSigmaCofibrant := by
  intro L M hLM T _ t₀ φ G _ hpt hstart
  obtain rfl : L = M := by
    apply Subtype.ext
    apply Submodule.ext
    intro w
    have hw : w = 0 := Subsingleton.elim w 0
    rw [hw]
    exact iff_of_true L.1.zero_mem M.1.zero_mem
  refine ⟨⟨fun z => G ((z.1, OnePoint.some 0), z.2), G.continuous.comp <|
      (continuous_fst.prodMk continuous_const).prodMk continuous_snd⟩,
    fun y => ?_, fun s => hpt _ s (Or.inl rfl), ?_⟩
  · exact (hstart (y, OnePoint.some 0)).trans (congrArg φ (K.structureMap_self L y))
  · rintro ⟨y, b⟩ s
    cases b using OnePoint.rec with
    | infty =>
      -- both sides are the basepoint of the target
      exact (hpt (K.structureMap L L hLM (y, ∞), OnePoint.some 0) s
        (Or.inl (K.structureMap_infty L L hLM y))).trans (hpt (y, ∞) s (Or.inr rfl)).symm
    | coe w =>
      have hw : w = 0 := Subsingleton.elim w 0
      subst hw
      exact congrArg (fun y' : K.space L => G ((y', OnePoint.some 0), s))
        (K.structureMap_self L y)

/-- A prespectrum on the universe `ℝ`. Each level is the Sierpiński space `Prop` with
basepoint `False`, and the structure maps are `i(x, a) = x ∧ a ≠ ∞`. -/
def sierpinskiPrespectrum :
    Prespectrum.{0, 0} (IndexingSet.univ : IndexingSet ℝ) where
  space _ := Prop
  base _ := False
  structureMap _ _ _ := ⟨fun z => z.1 ∧ z.2 ≠ ∞, continuous_Prop.mpr <|
    ((continuous_Prop.mp continuous_id).preimage
      continuous_fst).inter (isOpen_compl_singleton.preimage continuous_snd)⟩
  structureMap_base _ _ _ _ := propext ⟨fun hz => hz.1, False.elim⟩
  structureMap_infty _ _ _ _ := propext ⟨fun hz => hz.2 rfl, False.elim⟩
  structureMap_self _ _ :=
    propext ⟨fun hz => hz.1, fun hy => ⟨hy, OnePoint.coe_ne_infty _⟩⟩
  structureMap_trans _ _ _ _ _ _ _ _ := propext
    ⟨fun hz => ⟨hz.1.1, OnePoint.coe_ne_infty _⟩,
      fun hz => ⟨⟨hz.1, OnePoint.coe_ne_infty _⟩, OnePoint.coe_ne_infty _⟩⟩

/-- Non-instance: Σ-cofibrancy fails for the Sierpiński prespectrum. Its structure map
`i_{0,ℝ} : Prop ∧ S¹ → Prop` sends the whole line `{True} × ℝ`, which misses the basepoint, to one
point, and a homotopy separating points of that line cannot be extended. -/
theorem not_isSigmaCofibrant_sierpinskiPrespectrum
    : ¬ Prespectrum.IsSigmaCofibrant sierpinskiPrespectrum := by
  intro hsig
  have hfin : ∀ S : Submodule ℝ ℝ, FiniteDimensional ℝ S := fun _ => inferInstance
  let L : (IndexingSet.univ : IndexingSet ℝ) := ⟨⊥, hfin ⊥⟩
  let M : (IndexingSet.univ : IndexingSet ℝ) := ⟨⊤, hfin ⊤⟩
  have hperp : (1 : ℝ) ∈ (⊥ : Submodule ℝ ℝ)ᗮ := by
    rw [Submodule.bot_orthogonal_eq_top]
    exact Submodule.mem_top
  let p : ↥(M.1 ⊓ L.1ᗮ) := ⟨1, Submodule.mem_top, hperp⟩
  have htrue : IsOpen {z : (Prop × OnePoint ↥(M.1 ⊓ L.1ᗮ)) × unitInterval | z.1.1} :=
    continuous_Prop.mp (continuous_fst.comp continuous_fst)
  have hsnd : Continuous fun z : (Prop × OnePoint ↥(M.1 ⊓ L.1ᗮ)) × unitInterval => z.1.2 :=
    continuous_snd.comp continuous_fst
  have havoid : ∀ b : OnePoint ↥(M.1 ⊓ L.1ᗮ),
      IsOpen {z : (Prop × OnePoint ↥(M.1 ⊓ L.1ᗮ)) × unitInterval | z.1.2 ≠ b} :=
    fun b => isOpen_compl_singleton.preimage hsnd
  have hearly :
      IsOpen {z : (Prop × OnePoint ↥(M.1 ⊓ L.1ᗮ)) × unitInterval | (z.2 : ℝ) < 1} :=
    isOpen_lt (continuous_subtype_val.comp continuous_snd)
      continuous_const
  -- the homotopy removes the point `(True, p)` at time `1` only
  let G : C((Prop × OnePoint ↥(M.1 ⊓ L.1ᗮ)) × unitInterval, Prop) :=
    ⟨fun z => z.1.1 ∧ z.1.2 ≠ ∞ ∧ (z.1.2 ≠ OnePoint.some p ∨ (z.2 : ℝ) < 1),
      continuous_Prop.2 <|
        htrue.inter ((havoid ∞).inter ((havoid (OnePoint.some p)).union hearly))⟩
  obtain ⟨G', -, -, hG'⟩ := hsig L M le_top Prop False (ContinuousMap.id Prop) G rfl
    (by
      rintro ⟨y, b⟩ s (rfl | rfl)
      · exact propext ⟨fun hy => hy.1, False.elim⟩
      · exact propext ⟨fun hy => hy.2.1 rfl, False.elim⟩)
    (fun z => propext ⟨fun hz => ⟨hz.1, hz.2.1⟩,
      fun hz => ⟨hz.1, hz.2, Or.inr (show (0 : ℝ) < 1 from zero_lt_one)⟩⟩)
  have hdiff : (OnePoint.some (0 : ↥(M.1 ⊓ L.1ᗮ))) ≠ OnePoint.some p := by
    intro hp
    have hcoord := congrArg Subtype.val (OnePoint.coe_injective hp)
    exact (zero_ne_one : (0 : ℝ) ≠ 1) hcoord
  have hsame : sierpinskiPrespectrum.structureMap L M le_top (True, OnePoint.some 0) =
      sierpinskiPrespectrum.structureMap L M le_top (True, OnePoint.some p) :=
    propext (iff_of_true ⟨trivial, OnePoint.coe_ne_infty _⟩ ⟨trivial, OnePoint.coe_ne_infty _⟩)
  have hfinal := (hG' (True, OnePoint.some 0) 1).symm.trans
    ((congrArg (fun y => G' (y, 1)) hsame).trans (hG' (True, OnePoint.some p) 1))
  have habsurd : True ∧ OnePoint.some p ≠ ∞ ∧
      (OnePoint.some p ≠ OnePoint.some p ∨ ((1 : unitInterval) : ℝ) < 1) :=
    Eq.mp hfinal ⟨trivial, OnePoint.coe_ne_infty _, Or.inl hdiff⟩
  rcases habsurd.2.2 with hp | hlt
  · exact hp rfl
  · exact lt_irrefl (1 : ℝ) hlt

/-- If the prespectrum underlying a spectrum `E` is Σ-cofibrant, then `E` is a Σ-cofibrant
spectrum: one may choose `E` itself as the prespectrum, with the identity as unit. -/
theorem Spectrum.isSigmaCofibrant_of_obj {B : IndexingSet U}
    (E : Spectrum.{u, v} B) (hE : E.obj.IsSigmaCofibrant) :
    E.IsSigmaCofibrant := by
  refine ⟨E.obj, 𝟙 _, hE, fun _ φ => ⟨ObjectProperty.homMk φ, Category.id_comp _, ?_⟩⟩
  intro ψ hψ
  exact ObjectProperty.hom_ext _ ((Category.id_comp _).symm.trans hψ)

/-- If the universe is zero-dimensional, then every spectrum is Σ-cofibrant. -/
theorem Spectrum.isSigmaCofibrant_of_subsingleton
    [Subsingleton U] (E : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)) :
    E.IsSigmaCofibrant :=
  Spectrum.isSigmaCofibrant_of_obj E (Prespectrum.isSigmaCofibrant_of_subsingleton _)

/-- Σ-cofibrant spectra are tame. -/
theorem Spectrum.IsSigmaCofibrant.isTame {B : IndexingSet U}
    {E : Spectrum.{u, v} B} (hE : E.IsSigmaCofibrant) :
    E.IsTame := by
  refine ⟨E, 𝟙 E, 𝟙 E, hE, Nonempty.intro ?_, Nonempty.intro ?_⟩
  · exact Prespectrum.homotopyOfEq (by rw [Category.comp_id])
  · exact Prespectrum.homotopyOfEq (by rw [Category.comp_id])

/-- If the universe is zero-dimensional, then every spectrum is tame. -/
theorem Spectrum.isTame_of_subsingleton
    [Subsingleton U] (E : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)) :
    E.IsTame :=
  (Spectrum.isSigmaCofibrant_of_subsingleton E).isTame

/-- LEC prespectra are Σ-cofibrant, as this is part of the definition (EKMM X.4.1(iv): Σ-cofibrant
and every level LEC). -/
theorem Prespectrum.IsLEC.isSigmaCofibrant {B : IndexingSet U}
    {K : Prespectrum.{u, v} B} (hK : K.IsLEC) :
    K.IsSigmaCofibrant :=
  hK.sigmaCofibrant

/-- CW spectra are tame. Let `E ≅ LK` for a CW prespectrum `K` (EKMM X.4.1(v)). Then `K` is
LEC, so it is Σ-cofibrant; this makes `E` a Σ-cofibrant spectrum and therefore tame. -/
theorem Spectrum.isTame_of_isCW {B : IndexingSet U}
    (E : Spectrum.{u, v} B) (K : Prespectrum.{u, v} B)
    (ι : K ⟶ E.obj) (hK : K.IsCW)
    (hι : ∀ (F : Spectrum.{u, v} B) (φ : K ⟶ F.obj), ∃! ψ : E ⟶ F, ι ≫ ψ.hom = φ) :
    E.IsTame := by
  have hE : E.IsSigmaCofibrant := ⟨K, ι, hK.isLEC.isSigmaCofibrant, hι⟩
  exact hE.isTame

namespace SpectrumFamily

/-- Triviality passes along `F_L ≅ Σ^{M-L} F_M` in `S(U'; U)`: when all levels of `F_M` are
one-point spaces, the same holds for all levels of `F_L`. -/
theorem subsingleton_of_subsingleton
    (F : SpectrumFamily.{u, u', v} U U') (L M) (hLM : L.1 ≤ M.1)
    (hM : ∀ T, Subsingleton ((F.spectrum M).obj.space T)) (R) :
    Subsingleton ((F.spectrum L).obj.space R) := by
  -- the constant pairing at the basepoint
  let κ : SpacePairingHom (F.spectrum M).obj (∞ : OnePoint ↥(M.1 ⊓ L.1ᗮ)) (F.spectrum L).obj :=
    ⟨fun T => ContinuousMap.const _ ((F.spectrum L).obj.base T), fun _ _ => rfl, fun _ _ => rfl,
      fun T T' hT z _ => ((F.spectrum L).obj.structureMap_base T T' hT z.2).symm⟩
  have htriv : ∀ T z, (F.rho L M hLM).map T z = (F.spectrum L).obj.base T := by
    rintro T ⟨y, b⟩
    have := hM T
    have hy : y = (F.spectrum M).obj.base T := Subsingleton.elim _ _
    rw [hy]
    exact (F.rho L M hLM).map_base_left T b
  -- the identity and the constant map both factor this pairing
  have hconst := (F.rho_universal L M hLM _ κ).unique
    (y₁ := 𝟙 _) (y₂ := ObjectProperty.homMk (Prespectrum.constHom _ _))
    (fun T => ContinuousMap.ext fun z => htriv T z) (fun _ => ContinuousMap.ext fun _ => rfl)
  have hbase : ∀ y, y = (F.spectrum L).obj.base R := by
    intro y
    have hy := congrArg (fun φ : F.spectrum L ⟶ F.spectrum L => φ.hom.map R y) hconst
    exact hy
  exact ⟨fun y y' => (hbase y).trans (hbase y').symm⟩

/-- The map `ρ_{L,M}` of `S(U'; U)` is epimorphic: two maps out of `F_L` are equal as soon as their
composites with `ρ_{L,M}` are. -/
theorem hom_ext_rho
    (F : SpectrumFamily.{u, u', v} U U') (L M) (hLM : L.1 ≤ M.1)
    {G : Spectrum.{u', v} (IndexingSet.univ (U := U'))}
    (φ ψ : F.spectrum L ⟶ G)
    (hφψ : ∀ T z, φ.hom.map T ((F.rho L M hLM).map T z) =
      ψ.hom.map T ((F.rho L M hLM).map T z)) :
    φ = ψ := by
  let κ : SpacePairingHom (F.spectrum M).obj (∞ : OnePoint ↥(M.1 ⊓ L.1ᗮ)) G.obj :=
    ⟨fun T => (φ.hom.map T).comp ((F.rho L M hLM).map T),
      fun T b => (congrArg (φ.hom.map T) ((F.rho L M hLM).map_base_left T b)).trans
        (φ.hom.map_base T),
      fun T y => (congrArg (φ.hom.map T) ((F.rho L M hLM).map_base_right T y)).trans
        (φ.hom.map_base T),
      fun T T' hT z y =>
        (congrArg (φ.hom.map T') ((F.rho L M hLM).map_structureMap T T' hT z y)).trans
          (φ.hom.map_structureMap T T' hT _)⟩
  exact (F.rho_universal L M hLM G κ).unique (fun _ => rfl)
    (fun T => ContinuousMap.ext fun z => (hφψ T z).symm)

/-- The map of prespectra `ρ_{L,M}(-, b) : F_M → F_L` obtained by fixing a point
`b ∈ S^{M-L}`. -/
def rhoAt (F : SpectrumFamily.{u, u', v} U U')
    (L M : IndexingSet.univ (U := U)) (hLM : L.1 ≤ M.1)
    (b : OnePoint ↥(M.1 ⊓ L.1ᗮ)) :
    (F.spectrum M).obj ⟶ (F.spectrum L).obj :=
  ⟨fun T => ((F.rho L M hLM).map T).comp ⟨fun y => (y, b), continuous_id.prodMk continuous_const⟩,
    fun T => (F.rho L M hLM).map_base_left T b,
    fun T T' hT z => (F.rho L M hLM).map_structureMap T T' hT z b⟩

/-- The composite of a map `(Σ^∞_L Y)_pre → K` with a map of prespectra `K → K'`. -/
def sdComp {B : IndexingSet U'} {L : B}
    {Y : Type v} [TopologicalSpace Y] {y₀ : Y} {K K' : Prespectrum.{u', v} B}
    (ι : ShiftDesuspensionHom L y₀ K) (ψ : K ⟶ K') :
    ShiftDesuspensionHom L y₀ K' where
  map T hT := (ψ.map T).comp (ι.map T hT)
  map_infty T hT y := (congrArg (ψ.map T) (ι.map_infty T hT y)).trans (ψ.map_base T)
  map_base T hT z := (congrArg (ψ.map T) (ι.map_base T hT z)).trans (ψ.map_base T)
  map_structureMap T T' hT hT' z b y :=
    (congrArg (ψ.map T') (ι.map_structureMap T T' hT hT' z b y)).trans
      (ψ.map_structureMap T T' hT' _)

section Units

variable {g : IndexingSet.univ (U := U) → IndexingSet.univ (U := U')} {X : Type v}
  [TopologicalSpace X]
  {x₀ : X}

/-- Suppose `F, F' ∈ S(U'; U)` have units `ι_L : (Σ^∞_{gL} X)_pre → F_L` and `ι'_L`, with
the `ι_L` universal. If the `ρ`'s send `ι_M` and `ι'_M` to values of `ι_L` and `ι'_L` at one common
point, then the maps `F_L → F'_L` induced by the units assemble to a map `F → F'` in `S(U'; U)`. -/
theorem exists_hom_of_units
    (F F' : SpectrumFamily.{u, u', v} U U')
    (ι : ∀ L, ShiftDesuspensionHom (g L) x₀ (F.spectrum L).obj)
    (ι' : ∀ L, ShiftDesuspensionHom (g L) x₀ (F'.spectrum L).obj)
    (hι : ∀ L (G : Spectrum.{u', v} (IndexingSet.univ (U := U')))
      (κ : ShiftDesuspensionHom (g L) x₀ G.obj),
      ∃! θ : F.spectrum L ⟶ G, ∀ T hT, (θ.hom.map T).comp ((ι L).map T hT) = κ.map T hT)
    (hcomm : ∀ (L M : IndexingSet.univ (U := U)) (hLM : L.1 ≤ M.1)
      (T : IndexingSet.univ (U := U')) (hMT : (g M).1 ≤ T.1)
      (b : ↥(T.1 ⊓ (g M).1ᗮ)) (c : ↥(M.1 ⊓ L.1ᗮ)) (y : X),
      ∃ (hLT : (g L).1 ≤ T.1) (d : ↥(T.1 ⊓ (g L).1ᗮ)),
        (F.rho L M hLM).map T ((ι M).map T hMT (OnePoint.some b, y), OnePoint.some c) =
          (ι L).map T hLT (OnePoint.some d, y) ∧
        (F'.rho L M hLM).map T ((ι' M).map T hMT (OnePoint.some b, y), OnePoint.some c) =
          (ι' L).map T hLT (OnePoint.some d, y)) :
    ∃ θ : F ⟶ F', ∀ L T hT,
      ((θ.app L).hom.map T).comp ((ι L).map T hT) = (ι' L).map T hT := by
  choose ψ hψ _ using fun L => hι L (F'.spectrum L) (ι' L)
  -- compatibility with the `ρ`'s, first on the values of the unit `ι_M`
  have hvalues : ∀ (L M : IndexingSet.univ (U := U)) (hLM : L.1 ≤ M.1)
      (c : OnePoint ↥(M.1 ⊓ L.1ᗮ)) (T : IndexingSet.univ (U := U')) (hMT : (g M).1 ≤ T.1)
      (d : OnePoint ↥(T.1 ⊓ (g M).1ᗮ)) (y : X),
      (ψ L).hom.map T ((F.rho L M hLM).map T ((ι M).map T hMT (d, y), c)) =
        (F'.rho L M hLM).map T ((ι' M).map T hMT (d, y), c) := by
    intro L M hLM c T hMT d y
    cases c using OnePoint.rec with
    | infty =>
      exact (congrArg ((ψ L).hom.map T) ((F.rho L M hLM).map_base_right T _)).trans
        (((ψ L).hom.map_base T).trans ((F'.rho L M hLM).map_base_right T _).symm)
    | coe c =>
      cases d using OnePoint.rec with
      | infty =>
        rw [(ι M).map_infty T hMT y, (ι' M).map_infty T hMT y]
        exact (congrArg ((ψ L).hom.map T) ((F.rho L M hLM).map_base_left T _)).trans
          (((ψ L).hom.map_base T).trans ((F'.rho L M hLM).map_base_left T _).symm)
      | coe d =>
        obtain ⟨hLT, e, he, he'⟩ := hcomm L M hLM T hMT d c y
        exact (congrArg ((ψ L).hom.map T) he).trans
          ((DFunLike.congr_fun (hψ L T hLT) (OnePoint.some e, y)).trans he'.symm)
  refine ⟨⟨ψ, ?_⟩, hψ⟩
  rintro L M hLM T ⟨z, c⟩
  -- two maps out of `F_M` that agree on the unit are equal
  have hmaps := (hι M (F'.spectrum L) (sdComp (ι' M) (F'.rhoAt L M hLM c))).unique
    (y₁ := ObjectProperty.homMk (F.rhoAt L M hLM c ≫ (ψ L).hom))
    (y₂ := ObjectProperty.homMk ((ψ M).hom ≫ F'.rhoAt L M hLM c))
    (fun R hMR => ContinuousMap.ext fun q => hvalues L M hLM c R hMR q.1 q.2)
    (fun R hMR => ContinuousMap.ext fun q =>
      congrArg ((F'.rhoAt L M hLM c).map R) (DFunLike.congr_fun (hψ M R hMR) q))
  exact congrArg (fun θ : F.spectrum M ⟶ F'.spectrum L => θ.hom.map T z) hmaps

/-- Two objects of `S(U'; U)` whose units are universal, and are sent to matching points by
the `ρ`'s, are isomorphic in `S(U'; U)`. -/
theorem nonempty_iso_of_units
    (F F' : SpectrumFamily.{u, u', v} U U')
    (ι : ∀ L, ShiftDesuspensionHom (g L) x₀ (F.spectrum L).obj)
    (ι' : ∀ L, ShiftDesuspensionHom (g L) x₀ (F'.spectrum L).obj)
    (hι : ∀ L (G : Spectrum.{u', v} (IndexingSet.univ (U := U')))
      (κ : ShiftDesuspensionHom (g L) x₀ G.obj),
      ∃! θ : F.spectrum L ⟶ G, ∀ T hT, (θ.hom.map T).comp ((ι L).map T hT) = κ.map T hT)
    (hι' : ∀ L (G : Spectrum.{u', v} (IndexingSet.univ (U := U')))
      (κ : ShiftDesuspensionHom (g L) x₀ G.obj),
      ∃! θ : F'.spectrum L ⟶ G, ∀ T hT, (θ.hom.map T).comp ((ι' L).map T hT) = κ.map T hT)
    (hcomm : ∀ (L M : IndexingSet.univ (U := U)) (hLM : L.1 ≤ M.1)
      (T : IndexingSet.univ (U := U')) (hMT : (g M).1 ≤ T.1)
      (b : ↥(T.1 ⊓ (g M).1ᗮ)) (c : ↥(M.1 ⊓ L.1ᗮ)) (y : X),
      ∃ (hLT : (g L).1 ≤ T.1) (d : ↥(T.1 ⊓ (g L).1ᗮ)),
        (F.rho L M hLM).map T ((ι M).map T hMT (OnePoint.some b, y), OnePoint.some c) =
          (ι L).map T hLT (OnePoint.some d, y) ∧
        (F'.rho L M hLM).map T ((ι' M).map T hMT (OnePoint.some b, y), OnePoint.some c) =
          (ι' L).map T hLT (OnePoint.some d, y)) :
    Nonempty (F ≅ F') := by
  obtain ⟨α, hα⟩ := exists_hom_of_units F F' ι ι' hι hcomm
  obtain ⟨β, hβ⟩ := exists_hom_of_units F' F ι' ι hι' (fun L M hLM T hMT b c y => by
    obtain ⟨hLT, d, hd, hd'⟩ := hcomm L M hLM T hMT b c y
    exact ⟨hLT, d, hd', hd⟩)
  have hαβ : ∀ L, α.app L ≫ β.app L = 𝟙 (F.spectrum L) := by
    intro L
    refine (hι L (F.spectrum L) (ι L)).unique
      (y₁ := α.app L ≫ β.app L) (y₂ := 𝟙 _) (fun T hT => ContinuousMap.ext fun q => ?_) ?_
    · exact (congrArg ((β.app L).hom.map T) (DFunLike.congr_fun (hα L T hT) q)).trans
        (DFunLike.congr_fun (hβ L T hT) q)
    · exact fun _ _ => ContinuousMap.ext fun _ => rfl
  have hβα : ∀ L, β.app L ≫ α.app L = 𝟙 (F'.spectrum L) := by
    intro L
    refine (hι' L (F'.spectrum L) (ι' L)).unique
      (y₁ := β.app L ≫ α.app L) (y₂ := 𝟙 _) (fun T hT => ContinuousMap.ext fun q => ?_) ?_
    · exact (congrArg ((α.app L).hom.map T) (DFunLike.congr_fun (hβ L T hT) q)).trans
        (DFunLike.congr_fun (hα L T hT) q)
    · exact fun _ _ => ContinuousMap.ext fun _ => rfl
  refine Nonempty.intro
    { hom := α
      inv := β
      hom_inv_id := Hom.ext (funext fun L => ?_)
      inv_hom_id := Hom.ext (funext fun L => ?_) }
  · exact hαβ L
  · exact hβα L

end Units

/-- Uniqueness of `E(Y)` in `S(U; U)`: any two choices are isomorphic there. The maps determined by
the units respect the `ρ`'s, since `ρ_{L,M}(ι_M(b, y), c) = ι_L(b + c, y)`. -/
theorem OfSpace.nonempty_iso
    {Y : Type v} [TopologicalSpace Y] {y₀ : Y}
    (E₁ E₂ : OfSpace.{u, v} (U := U) y₀) :
    Nonempty (E₁.toSpectrumFamily ≅ E₂.toSpectrumFamily) := by
  refine nonempty_iso_of_units (g := fun L => L) _ _ E₁.unit E₂.unit
    E₁.unit_universal E₂.unit_universal ?_
  intro L M hLM T hMT b c y
  have hmem : (b : U) + c ∈ T.1 ⊓ L.1ᗮ :=
    ⟨add_mem b.2.1 (hMT c.2.1), add_mem (Submodule.orthogonal_le hLM b.2.2) c.2.2⟩
  refine ⟨hLM.trans hMT, ⟨(b : U) + c, hmem⟩, ?_, ?_⟩
  · exact E₁.rho_unit L M hLM T hMT b c _ y rfl
  · exact E₂.rho_unit L M hLM T hMT b c _ y rfl

/-- Uniqueness of `E_j(Y)` in `S(U'; U)`: any two choices are isomorphic there. The maps determined
by the units respect the `ρ`'s, since `ρ_{L,M}(ι_M(b, y), c) = ι_L(b + j c, y)`; here `j c ⊥ jL`
because `j` preserves inner products. -/
theorem OfIsometry.nonempty_iso
    {j : U →ₗᵢ[ℝ] U'} {Y : Type v} [TopologicalSpace Y] {y₀ : Y}
    (E₁ E₂ : OfIsometry.{u, u', v} j y₀) :
    Nonempty (E₁.toSpectrumFamily ≅ E₂.toSpectrumFamily) := by
  refine nonempty_iso_of_units (g := IndexingSet.mapIsometry j) _ _ E₁.unit E₂.unit
    E₁.unit_universal E₂.unit_universal ?_
  intro L M hLM T hMT b c y
  have horth : j c ∈ (IndexingSet.mapIsometry j L).1ᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 ?_
    rintro _ ⟨w, hw, rfl⟩
    have hzero := (Submodule.mem_orthogonal L.1 (c : U)).1 c.2.2 w hw
    exact (j.inner_map_map w c).trans hzero
  have hmem : (b : U') + j c ∈ T.1 ⊓ (IndexingSet.mapIsometry j L).1ᗮ :=
    ⟨add_mem b.2.1 (hMT (Submodule.mem_map_of_mem c.2.1)),
      add_mem (Submodule.orthogonal_le (Submodule.map_mono hLM) b.2.2) horth⟩
  refine ⟨(Submodule.map_mono hLM).trans hMT, ⟨(b : U') + j c, hmem⟩, ?_, ?_⟩
  · exact E₁.rho_unit L M hLM T hMT b c _ y rfl
  · exact E₂.rho_unit L M hLM T hMT b c _ y rfl

/-- Triviality of `E(*)`: over a point, all levels of `E(*)_L = Σ^∞_L *` are points. -/
theorem OfSpace.subsingleton_of_unit
    (F : OfSpace.{u, v} (U := U) PUnit.unit.{v + 1})
    (L T) : Subsingleton ((F.spectrum L).obj.space T) := by
  let κ : ShiftDesuspensionHom L PUnit.unit.{v + 1} (F.spectrum L).obj :=
    { map := fun R _ => ContinuousMap.const _ ((F.spectrum L).obj.base R)
      map_infty := fun _ _ _ => rfl
      map_base := fun _ _ _ => rfl
      map_structureMap := fun R R' _ hR _ c _ =>
        ((F.spectrum L).obj.structureMap_base R R' hR (OnePoint.some c)).symm }
  -- the identity and the constant map agree on the unit
  have hconst := (F.unit_universal L _ κ).unique
    (y₁ := 𝟙 _) (y₂ := ObjectProperty.homMk (Prespectrum.constHom _ _))
    (fun R hR => ContinuousMap.ext fun q => (F.unit L).map_base R hR q.1)
    (fun _ _ =>
      ContinuousMap.ext fun _ => rfl)
  have hbase : ∀ y, y = (F.spectrum L).obj.base T := by
    intro y
    have hy := congrArg (fun θ : F.spectrum L ⟶ F.spectrum L => θ.hom.map T y) hconst
    exact hy
  exact ⟨fun y y' => (hbase y).trans (hbase y').symm⟩

/-- The level spectrum `E(Y)_L` is a shift desuspension `Σ^∞_L Y`. -/
theorem OfSpace.exists_shiftDesuspension
    {Y : Type v} [TopologicalSpace Y] {y₀ : Y}
    (F : OfSpace.{u, v} (U := U) y₀) (L) :
    ∃ D : ShiftDesuspension.{u, v, v} L y₀, D.spectrum = F.spectrum L :=
  ⟨⟨F.spectrum L, F.unit L, F.unit_universal L⟩, rfl⟩

/-- Triviality of `E_j(*)`: over a point, all levels of `E_j(*)_L = Σ^∞_{jL} *` are points. -/
theorem OfIsometry.subsingleton_of_unit
    {j : U →ₗᵢ[ℝ] U'} (F : OfIsometry.{u, u', v} j PUnit.unit.{v + 1})
    (L T) : Subsingleton ((F.spectrum L).obj.space T) := by
  let κ : ShiftDesuspensionHom (IndexingSet.mapIsometry j L) PUnit.unit.{v + 1}
      (F.spectrum L).obj :=
    { map := fun R _ => ContinuousMap.const _ ((F.spectrum L).obj.base R)
      map_infty := fun _ _ _ => rfl
      map_base := fun _ _ _ => rfl
      map_structureMap := fun R R' _ hR _ c _ =>
        ((F.spectrum L).obj.structureMap_base R R' hR (OnePoint.some c)).symm }
  -- the identity and the constant map agree on the unit
  have hconst := (F.unit_universal L _ κ).unique
    (y₁ := 𝟙 _) (y₂ := ObjectProperty.homMk (Prespectrum.constHom _ _))
    (fun R hR => ContinuousMap.ext fun q => (F.unit L).map_base R hR q.1)
    (fun _ _ =>
      ContinuousMap.ext fun _ => rfl)
  have hbase : ∀ y, y = (F.spectrum L).obj.base T := by
    intro y
    have hy := congrArg (fun θ : F.spectrum L ⟶ F.spectrum L => θ.hom.map T y) hconst
    exact hy
  exact ⟨fun y y' => (hbase y).trans (hbase y').symm⟩

/-- The level spectrum `E_j(Y)_L` is a shift desuspension `Σ^∞_{jL} Y` over the universe `U'`. -/
theorem OfIsometry.exists_shiftDesuspension
    {j : U →ₗᵢ[ℝ] U'} {Y : Type v} [TopologicalSpace Y] {y₀ : Y}
    (F : OfIsometry.{u, u', v} j y₀) (L) :
    ∃ D : ShiftDesuspension.{u', v, v} (IndexingSet.mapIsometry j L) y₀,
      D.spectrum = F.spectrum L :=
  ⟨⟨F.spectrum L, F.unit L, F.unit_universal L⟩, rfl⟩

/-- If every level of `E'` is a point, then there is only one map `E_V → E'`. -/
theorem subsingleton_functionPrespectrum
    (E : SpectrumFamily.{u, u', v} U U')
    (E' : Spectrum.{u', v} (IndexingSet.univ (U := U')))
    (hE' : ∀ Z, Subsingleton (E'.obj.space Z)) (V) :
    Subsingleton ((E.functionPrespectrum E').space V) := by
  refine ⟨fun (φ ψ : E.spectrum V ⟶ E') => ObjectProperty.hom_ext _ (Prespectrum.Hom.ext
    (funext fun T => ContinuousMap.ext fun _ => ?_))⟩
  exact @Subsingleton.elim _ (hE' T) _ _

/-- The adjoint structure map `S_{U'}(E_V, E') → Ω^{W-V} S_{U'}(E_W, E')`, `g ↦ (a ↦ g ∘ ρ_{V,W}(-, a))`,
is injective: `ρ_{V,W}` is an isomorphism `E_W ∧ S^{W-V} ≅ E_V`, so `g` is determined by the maps
`g ∘ ρ_{V,W}(-, a)`. -/
theorem functionPrespectrum_adjointStructureMap_injective
    (E : SpectrumFamily.{u, u', v} U U')
    (E' : Spectrum.{u', v} (IndexingSet.univ (U := U')))
    (V W) (h : V.1 ≤ W.1) :
    Function.Injective ((E.functionPrespectrum E').adjointStructureMap V W h) := by
  intro φ ψ hφψ
  refine E.hom_ext_rho V W h φ ψ fun T z => ?_
  exact congrArg (fun ω : ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ))
    ((E.functionPrespectrum E').base W) => (ω.1 z.2 : E.spectrum W ⟶ E').hom.map T z.1) hφψ

section Function

variable {U' : Type u}
  [NormedAddCommGroup U']
  [InnerProductSpace ℝ U']
  (E : SpectrumFamily.{u, u, u} U U')
  (E' : Spectrum.{u, u} (IndexingSet.univ (U := U')))

/-- Where the spaces `S_{U'}(E_V, E')` form a spectrum, `F(E, E')` is that spectrum. -/
theorem nonempty_function_iso
    (h : (E.functionPrespectrum E').IsSpectrum) :
    Nonempty (E.function E' ≅ ⟨E.functionPrespectrum E', h⟩) :=
  ⟨(asIso (spectrificationAdjunction _).counit).app ⟨E.functionPrespectrum E', h⟩⟩

/-- `F(E, *) = *`: when all levels of the target spectrum are points, so are all levels of the
function spectrum. -/
theorem subsingleton_function
    (hE' : ∀ Z, Subsingleton (E'.obj.space Z)) (V) :
    Subsingleton ((E.function E').obj.space V) := by
  have hs := E.subsingleton_functionPrespectrum E' hE'
  -- a prespectrum of points is a spectrum
  have h : (E.functionPrespectrum E').IsSpectrum := fun L M hLM => by
    have := hs L
    have : Subsingleton (ContinuousMap.BasedMap (∞ : OnePoint ↥(M.1 ⊓ L.1ᗮ))
        ((E.functionPrespectrum E').base M)) :=
      ⟨fun a b => Subtype.ext (ContinuousMap.ext fun _ => (hs M).elim _ _)⟩
    exact isHomeomorph_iff_exists_inverse.2 ⟨continuous_of_const fun _ _ => Subsingleton.elim _ _,
      fun _ => (E.functionPrespectrum E').base L, fun _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _, continuous_const⟩
  obtain ⟨e⟩ := E.nonempty_function_iso E' h
  exact (Function.LeftInverse.injective (g := e.inv.hom.map V) fun x =>
    congrArg (fun f : E.function E' ⟶ E.function E' => f.hom.map V x) e.hom_inv_id).subsingleton

end Function

end SpectrumFamily

section ZeroDim

variable {U₀ : Type u}
  [NormedAddCommGroup U₀]
  [InnerProductSpace ℝ U₀]
  [Subsingleton U₀]

/-- A zero-dimensional universe has `0` as its sole finite-dimensional subspace. -/
instance subsingleton_univ_of_subsingleton
    : Subsingleton (IndexingSet.univ : IndexingSet U₀) := by
  refine ⟨fun L M => Subtype.ext (Submodule.ext fun w => ?_)⟩
  have hw : w = 0 := Subsingleton.elim w 0
  rw [hw]
  exact iff_of_true L.1.zero_mem M.1.zero_mem

/-- In a zero-dimensional universe all the complements `M - L` vanish. -/
instance subsingleton_diff_of_subsingleton
    (L M : (IndexingSet.univ : IndexingSet U₀)) :
    Subsingleton ↥(M.1 ⊓ L.1ᗮ) :=
  ⟨fun c d => Subtype.ext (Subsingleton.elim c.1 d.1)⟩

/-- In a zero-dimensional universe each sphere `S^{M-L}` is `S⁰` with the discrete
topology. -/
instance discrete_sphere_of_subsingleton
    (L M : (IndexingSet.univ : IndexingSet U₀)) :
    DiscreteTopology (OnePoint ↥(M.1 ⊓ L.1ᗮ)) := by
  have hfinite : Finite (OnePoint ↥(M.1 ⊓ L.1ᗮ)) :=
    inferInstanceAs (Finite (Option ↥(M.1 ⊓ L.1ᗮ)))
  infer_instance

/-- A based space `(A, a₀)` viewed as a prespectrum over a zero-dimensional universe, with
structure map `i(y, c) = y` whenever `c ≠ ∞`. -/
def zeroDimPre
    {A : Type v} [TopologicalSpace A] (a₀ : A) :
    Prespectrum.{u, v}
      (IndexingSet.univ : IndexingSet U₀) where
  space _ := A
  base _ := a₀
  structureMap _ _ _ := ⟨fun q => q.2.elim a₀ fun _ => q.1,
    continuous_prod_of_discrete_right.2 fun c => by
      cases c using OnePoint.rec with
      | infty => exact continuous_const
      | coe _ => exact continuous_id⟩
  structureMap_base _ _ _ c := by
    cases c using OnePoint.rec with
    | infty => rfl
    | coe _ => rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans := fun _ _ _ _ _ _ _ _ => rfl

/-- Every prespectrum over a zero-dimensional universe is already a spectrum. -/
theorem isSpectrum_of_subsingleton
    (K : Prespectrum.{u, v} (IndexingSet.univ : IndexingSet U₀)) :
    K.IsSpectrum := by
  intro L M hLM
  obtain rfl : L = M := Subsingleton.elim L M
  have hself : ∀ y : K.space L,
      K.structureMap L L hLM (y, OnePoint.some (0 : ↥(L.1 ⊓ L.1ᗮ))) = y :=
    fun y => K.structureMap_self L y
  -- a based map `S⁰ → K_L` is determined by its value at `0`
  let e : K.space L ≃ₜ ContinuousMap.BasedMap (∞ : OnePoint ↥(L.1 ⊓ L.1ᗮ)) (K.base L) :=
    { toFun := K.adjointStructureMap L L hLM
      invFun := fun ω => ω.1 (OnePoint.some (0 : ↥(L.1 ⊓ L.1ᗮ)))
      left_inv := fun y => hself y
      right_inv := fun ω => Subtype.ext (ContinuousMap.ext fun c => by
        cases c using OnePoint.rec with
        | infty => exact (K.structureMap_infty L L hLM _).trans ω.2.symm
        | coe d =>
          rw [Subsingleton.elim d 0]
          exact hself _)
      continuous_toFun := (K.structureMap L L hLM).curry.continuous.subtype_mk _
      continuous_invFun :=
        (continuous_eval_const _).comp continuous_subtype_val }
  exact e.isHomeomorph

/-- Over a zero-dimensional universe `F(E, E')` is the space of maps `S_{U'}(E_0, E')`. -/
theorem SpectrumFamily.nonempty_function_homeomorph
    {U' : Type u} [NormedAddCommGroup U'] [InnerProductSpace ℝ U']
    (E : SpectrumFamily.{u, u, u} U₀ U')
    (E' : Spectrum.{u, u} (IndexingSet.univ (U := U'))) (V) :
    Nonempty ((E.function E').obj.space V ≃ₜ (E.spectrum V ⟶ E')) := by
  obtain ⟨e⟩ := E.nonempty_function_iso E' (isSpectrum_of_subsingleton _)
  exact ⟨{
    toFun := e.hom.hom.map V
    invFun := e.inv.hom.map V
    left_inv := fun x =>
      congrArg (fun f : E.function E' ⟶ E.function E' => f.hom.map V x) e.hom_inv_id
    right_inv := fun x => congrArg (fun f : (⟨E.functionPrespectrum E', _⟩ : Spectrum _) ⟶
      ⟨E.functionPrespectrum E', isSpectrum_of_subsingleton _⟩ => f.hom.map V x) e.inv_hom_id
    continuous_toFun := (e.hom.hom.map V).continuous
    continuous_invFun := (e.inv.hom.map V).continuous }⟩

/-- A based space `(A, a₀)` viewed as a spectrum over a zero-dimensional universe. -/
def zeroDimSpectrum
    {A : Type v} [TopologicalSpace A] (a₀ : A) :
    Spectrum.{u, v}
      (IndexingSet.univ : IndexingSet U₀) :=
  ⟨zeroDimPre a₀, isSpectrum_of_subsingleton _⟩

variable {U₁ : Type u'}
  [NormedAddCommGroup U₁]
  [InnerProductSpace ℝ U₁]
  [Subsingleton U₁]

variable {Z : Type v}
  [TopologicalSpace Z]
  (z₀ : Z)

/-- Over zero-dimensional universes, the pairing `ρ_{L,M} : Z ∧ S⁰ → Z` that sends
`(y, c)` to `y` whenever `c ≠ ∞`. -/
def zeroDimRho
    (L M : (IndexingSet.univ : IndexingSet U₁)) :
    SpacePairingHom
      (zeroDimSpectrum (U₀ := U₀) z₀).obj
      (∞ : OnePoint ↥(M.1 ⊓ L.1ᗮ))
      (zeroDimSpectrum (U₀ := U₀) z₀).obj where
  map _ := ⟨fun p => p.2.elim z₀ fun _ => p.1, by
    refine continuous_prod_of_discrete_right.2 fun c => ?_
    cases c using OnePoint.rec with
    | infty => exact continuous_const
    | coe _ => exact continuous_id⟩
  map_base_left _ c := by
    cases c using OnePoint.rec with
    | infty => rfl
    | coe _ => rfl
  map_base_right _ _ := rfl
  map_structureMap _ _ _ p d := by
    obtain ⟨y, c⟩ := p
    cases c using OnePoint.rec with
    | infty => cases d using OnePoint.rec <;> rfl
    | coe _ => cases d using OnePoint.rec <;> rfl

/-- The constant object of `S(U₀; U₁)`, whose spectra `E_L` all have level `(Z, z₀)`. -/
def zeroDimFamily :
    SpectrumFamily.{u', u, v}
      U₁ U₀ where
  spectrum _ := zeroDimSpectrum z₀
  rho L M _ := zeroDimRho z₀ L M
  rho_universal L M _ G κ := by
    have hzero : ∀ T y (c : ↥(M.1 ⊓ L.1ᗮ)), κ.map T (y, OnePoint.some 0) =
        κ.map T (y, OnePoint.some c) := fun T y c => by rw [Subsingleton.elim c 0]
    let θ : Prespectrum.Hom (zeroDimSpectrum (U₀ := U₀) z₀).obj G.obj :=
      { map := fun T => (κ.map T).comp
          ⟨fun y => (y, OnePoint.some 0), continuous_id.prodMk continuous_const⟩
        map_base := fun T => κ.map_base_left T _
        map_structureMap := fun T T' hT p => by
          obtain ⟨y, c⟩ := p
          cases c using OnePoint.rec with
          | coe d => exact κ.map_structureMap T T' hT (y, OnePoint.some d) _
          | infty =>
            exact (κ.map_base_left T' _).trans (G.obj.structureMap_infty T T' hT _).symm }
    refine ⟨ObjectProperty.homMk θ, fun T => ContinuousMap.ext fun p => ?_, fun ψ hψ => ?_⟩
    · obtain ⟨y, c⟩ := p
      cases c using OnePoint.rec with
      | coe d => exact hzero T y d
      | infty => exact (κ.map_base_left T _).trans (κ.map_base_right T y).symm
    · refine ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun T =>
        ContinuousMap.ext fun y => ?_))
      exact DFunLike.congr_fun (hψ T) (y, OnePoint.some 0)
  rho_self _ _ _ := rfl
  rho_trans _ _ _ _ _ _ _ _ _ := rfl

/-- Over a zero-dimensional universe, the unit of `Σ^∞_L Z`, given by `η_M(c, y) = y`
for `c ≠ ∞`; `zeroDimUnit_universal` is its universal property. -/
def zeroDimUnit
    (L : (IndexingSet.univ : IndexingSet U₀)) :
    ShiftDesuspensionHom L z₀
      (zeroDimSpectrum (U₀ := U₀) z₀).obj where
  map _ _ := ⟨fun p => p.1.elim z₀ fun _ => p.2, by
    refine continuous_prod_of_discrete_left.2 fun c => ?_
    cases c using OnePoint.rec with
    | infty => exact continuous_const
    | coe _ => exact continuous_id⟩
  map_infty _ _ _ := rfl
  map_base _ _ c := by
    cases c using OnePoint.rec with
    | infty => rfl
    | coe _ => rfl
  map_structureMap := fun _ _ _ _ _ _ _ => rfl

/-- Over a zero-dimensional universe, the spectrum with level `(Z, z₀)` is `Σ^∞_L Z`,
with `zeroDimUnit` as its universal map. -/
theorem zeroDimUnit_universal
    (L : (IndexingSet.univ : IndexingSet U₀))
    (G : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U₀))
    (κ : ShiftDesuspensionHom L z₀ G.obj) :
    ∃! θ : zeroDimSpectrum (U₀ := U₀) z₀ ⟶ G,
      ∀ M hLM, (θ.hom.map M).comp ((zeroDimUnit z₀ L).map M hLM) = κ.map M hLM := by
  have hle : ∀ M : (IndexingSet.univ : IndexingSet U₀), L.1 ≤ M.1 := fun M =>
    le_of_eq (congrArg Subtype.val (Subsingleton.elim L M))
  have hzero : ∀ (M : (IndexingSet.univ : IndexingSet U₀)) (hLM : L.1 ≤ M.1)
      (c : ↥(M.1 ⊓ L.1ᗮ)) y,
      κ.map M (hle M) (OnePoint.some 0, y) = κ.map M hLM (OnePoint.some c, y) :=
    fun M hLM c y => by rw [Subsingleton.elim c 0]
  let θ : Prespectrum.Hom (zeroDimSpectrum (U₀ := U₀) z₀).obj G.obj :=
    { map := fun M => (κ.map M (hle M)).comp
        ⟨fun y => (OnePoint.some 0, y), continuous_const.prodMk continuous_id⟩
      map_base := fun M => κ.map_base M _ _
      map_structureMap := fun M M' hM p => by
        obtain ⟨y, c⟩ := p
        cases c using OnePoint.rec with
        | coe d =>
          exact (hzero M' ((hle M).trans hM) _ y).trans
            (κ.map_structureMap M M' (hle M) hM 0 d y)
        | infty => exact (κ.map_base M' _ _).trans (G.obj.structureMap_infty M M' hM _).symm }
  refine ⟨ObjectProperty.homMk θ, fun M hLM => ContinuousMap.ext fun p => ?_, fun ψ hψ => ?_⟩
  · obtain ⟨c, y⟩ := p
    cases c using OnePoint.rec with
    | coe d => exact hzero M hLM d y
    | infty => exact (κ.map_base M _ _).trans (κ.map_infty M hLM y).symm
  · refine ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun M =>
      ContinuousMap.ext fun y => ?_))
    exact DFunLike.congr_fun (hψ M (hle M)) (OnePoint.some 0, y)

end ZeroDim

/-- `ℝ⁰`, as a universe of dimension zero. -/
abbrev RealZero : Type :=
  EuclideanSpace ℝ (Fin 0)

/-- Any two points of `ℝ⁰` are equal. -/
instance :
    Subsingleton RealZero :=
  (EuclideanSpace.equiv (Fin 0) ℝ).injective.subsingleton

/-- Degenerate `E(X)`: take the universe `ℝ⁰` and `X = *`. Then `E(*)_L = Σ^∞_L * = *`, and each
`ρ_{L,M}` is the isomorphism `* ∧ S⁰ ≅ *`. -/
noncomputable def SpectrumFamily.OfSpace.degenerate
    : SpectrumFamily.OfSpace.{0, 0}
      (U := RealZero) PUnit.unit where
  toSpectrumFamily :=
    zeroDimFamily PUnit.unit
  unit L := zeroDimUnit PUnit.unit L
  unit_universal L := zeroDimUnit_universal PUnit.unit L
  rho_unit := fun _ _ _ _ _ _ _ _ _ _ => rfl

/-- Degenerate `E_j(X)`: take `j` to be the identity of `ℝ⁰` and `X = *`. -/
noncomputable def SpectrumFamily.OfIsometry.degenerate
    : SpectrumFamily.OfIsometry.{0, 0, 0}
      (LinearIsometry.id : RealZero →ₗᵢ[ℝ] RealZero)
      PUnit.unit where
  toSpectrumFamily :=
    zeroDimFamily PUnit.unit
  unit _ := zeroDimUnit PUnit.unit _
  unit_universal := fun _ => zeroDimUnit_universal PUnit.unit _
  rho_unit := fun _ _ _ _ _ _ _ _ _ _ => rfl

end CoordinateFree

universe w₁ w₂

open CategoryTheory CoordinateFree
open OnePoint Filter Topology

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Tame

section Smash

variable {P Q R : Type*}
  [TopologicalSpace P]
  [TopologicalSpace Q]
  [TopologicalSpace R]

/-- Extends `f : P × Q → R` to a map `OnePoint P × OnePoint Q → OnePoint R` whose value is `∞` on
the wedge, that is, as soon as one of the coordinates is `∞`. -/
def smashExt
    (f : P × Q → R) (z : OnePoint P × OnePoint Q) :
    OnePoint R :=
  z.1.elim ∞ fun x => z.2.elim ∞ fun y => (f (x, y) : OnePoint R)

/-- If `f` is continuous and the preimage of each closed compact set is contained in a product of
closed compact sets, then the smash extension of `f` is continuous. -/
theorem continuous_smashExt
    {f : P × Q → R} (hf : Continuous f)
    (hproper : ∀ S : Set R, IsClosed S → IsCompact S →
      ∃ (A : Set P) (B : Set Q),
        IsClosed A ∧ IsCompact A ∧ IsClosed B ∧ IsCompact B ∧ f ⁻¹' S ⊆ A ×ˢ B) :
    Continuous (smashExt f) := by
  have hwedge : ∀ (s : OnePoint P) (t : OnePoint Q), (s = ∞ ∨ t = ∞) →
      ContinuousAt (smashExt f) (s, t) := by
    intro s t hst
    have hinfty : smashExt f (s, t) = ∞ := by
      rcases hst with rfl | rfl
      · rfl
      · cases s using OnePoint.rec <;> rfl
    rw [ContinuousAt, hinfty]
    rw [hasBasis_nhds_infty.tendsto_right_iff]
    rintro S ⟨hSc, hSk⟩
    obtain ⟨A, B, hAc, hAk, hBc, hBk, hsub⟩ := hproper S hSc hSk
    -- Outside either compact set the value lies outside `S`.
    have hout : ∀ (m : OnePoint P) (n : OnePoint Q),
        (m ∈ (OnePoint.some '' A : Set (OnePoint P))ᶜ ∨
          n ∈ (OnePoint.some '' B : Set (OnePoint Q))ᶜ) →
        smashExt f (m, n) ∈ (OnePoint.some '' Sᶜ ∪ {∞} : Set (OnePoint R)) := by
      intro m n hmn
      cases m using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe x =>
        cases n using OnePoint.rec with
        | infty => exact Or.inr rfl
        | coe y =>
          refine Or.inl ⟨f (x, y), fun hS => ?_, rfl⟩
          have hxy : (x, y) ∈ A ×ˢ B := hsub hS
          rcases hmn with hm | hn
          · exact hm ⟨x, hxy.1, rfl⟩
          · exact hn ⟨y, hxy.2, rfl⟩
    rcases hst with rfl | rfl
    · have hA : (OnePoint.some '' A : Set (OnePoint P))ᶜ ∈ 𝓝 (∞ : OnePoint P) :=
        (isOpen_compl_image_coe.2 ⟨hAc, hAk⟩).mem_nhds infty_notMem_image_coe
      filter_upwards [prod_mem_nhds hA (univ_mem : Set.univ ∈ 𝓝 t)] with ⟨m, n⟩ hmn
      exact hout m n (Or.inl hmn.1)
    · have hB : (OnePoint.some '' B : Set (OnePoint Q))ᶜ ∈ 𝓝 (∞ : OnePoint Q) :=
        (isOpen_compl_image_coe.2 ⟨hBc, hBk⟩).mem_nhds infty_notMem_image_coe
      filter_upwards [prod_mem_nhds (univ_mem : Set.univ ∈ 𝓝 s) hB] with ⟨m, n⟩ hmn
      exact hout m n (Or.inr hmn.2)
  refine continuous_iff_continuousAt.2 ?_
  rintro ⟨s, t⟩
  cases s using OnePoint.rec with
  | infty => exact hwedge _ _ (Or.inl rfl)
  | coe x =>
    cases t using OnePoint.rec with
    | infty => exact hwedge _ _ (Or.inr rfl)
    | coe y =>
      -- near a finite point, compute in `P × Q`
      rw [ContinuousAt, nhds_prod_eq]
      rw [nhds_coe_eq, nhds_coe_eq, prod_map_map_eq]
      rw [tendsto_map'_iff, ← nhds_prod_eq]
      exact (continuous_coe.comp hf).continuousAt

omit [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R] in
/-- When `f` is injective, every map that is constant on the wedge factors through the smash
extension of `f`. -/
theorem factorsThrough_smashExt
    {f : P × Q → R} (hf : Function.Injective f)
    {S : Type*} (k : OnePoint P × OnePoint Q → S) (s₀ : S)
    (hk : ∀ z, (z.1 = ∞ ∨ z.2 = ∞) → k z = s₀) :
    Function.FactorsThrough k (smashExt f) := by
  have hcases : ∀ z : OnePoint P × OnePoint Q, (z.1 = ∞ ∨ z.2 = ∞) ∨
      ∃ (x : P) (y : Q), z = ((x : OnePoint P), (y : OnePoint Q)) := by
    rintro ⟨m, n⟩
    cases m using OnePoint.rec with
    | infty => exact Or.inl (Or.inl rfl)
    | coe x =>
      cases n using OnePoint.rec with
      | infty => exact Or.inl (Or.inr rfl)
      | coe y => exact Or.inr ⟨x, y, rfl⟩
  have hwedge : ∀ z : OnePoint P × OnePoint Q, (z.1 = ∞ ∨ z.2 = ∞) → smashExt f z = ∞ := by
    rintro ⟨m, n⟩ hmn
    cases m using OnePoint.rec with
    | infty => rfl
    | coe x =>
      cases n using OnePoint.rec with
      | infty => rfl
      | coe y =>
        rcases hmn with hm | hn
        · exact absurd hm (OnePoint.coe_ne_infty x)
        · exact absurd hn (OnePoint.coe_ne_infty y)
  intro z z' hzz'
  rcases hcases z with hz | ⟨x, y, rfl⟩
  · rcases hcases z' with hz' | ⟨x', y', rfl⟩
    · exact (hk z hz).trans (hk z' hz').symm
    · exact absurd (hzz'.symm.trans (hwedge z hz)) (OnePoint.coe_ne_infty (f (x', y')))
  · rcases hcases z' with hz' | ⟨x', y', rfl⟩
    · exact absurd (hzz'.trans (hwedge z' hz')) (OnePoint.coe_ne_infty (f (x, y)))
    · have hcoe : OnePoint.some (f (x, y)) = OnePoint.some (f (x', y')) := hzz'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hf (OnePoint.coe_injective hcoe))
      rfl

end Smash

section Family

variable {U : Type w₁}
  [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U]
  {U' : Type w₂}
  [NormedAddCommGroup U']
  [InnerProductSpace ℝ U']
  [Subsingleton U']

/-- For `L ⊆ M`, the sum map `Mᗮ × (M - L) → Lᗮ` taking `(b, c)` to `c + b`. -/
def addMap
    (L M : (IndexingSet.univ : IndexingSet U)) (hLM : L.1 ≤ M.1) :
    ↥(M.1ᗮ) × ↥(M.1 ⊓ L.1ᗮ) → ↥(L.1ᗮ) :=
  fun z => ⟨z.2 + z.1, add_mem z.2.2.2 (Submodule.orthogonal_le hLM z.1.2)⟩

omit [FiniteDimensional ℝ U] in
/-- The sum map `addMap` is continuous. -/
theorem continuous_addMap
    (L M : (IndexingSet.univ : IndexingSet U)) (hLM : L.1 ≤ M.1) :
    Continuous (addMap L M hLM) := by
  have hadd : Continuous fun z : ↥(M.1ᗮ) × ↥(M.1 ⊓ L.1ᗮ) => (z.2 : U) + (z.1 : U) :=
    (continuous_subtype_val.comp continuous_snd).add
      (continuous_subtype_val.comp continuous_fst)
  exact hadd.subtype_mk _

omit [FiniteDimensional ℝ U] in
/-- The sum map `addMap` is injective, because `M` and `Mᗮ` meet only in `0`. -/
theorem injective_addMap
    (L M : (IndexingSet.univ : IndexingSet U)) (hLM : L.1 ≤ M.1) :
    Function.Injective (addMap L M hLM) := by
  rintro ⟨b, c⟩ ⟨b', c'⟩ heq
  have hadd : (c : U) + b = c' + b' := congrArg Subtype.val heq
  have hdiff : (c : U) - c' = b' - b :=
    sub_eq_sub_iff_add_eq_add.2 (hadd.trans (add_comm _ _))
  have hin : (c : U) - c' ∈ M.1 := sub_mem c.2.1 c'.2.1
  have hperp : (c : U) - c' ∈ M.1ᗮ := by
    rw [hdiff]
    exact sub_mem b'.2 b.2
  have hzero : (c : U) - c' = 0 :=
    inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hin hperp)
  obtain rfl : c = c' := Subtype.ext (sub_eq_zero.1 hzero)
  obtain rfl : b = b' := Subtype.ext (add_left_cancel hadd)
  rfl

/-- The preimage of a compact set under `addMap` is contained in a product of closed balls: as
`c ⊥ b`, both `‖c‖` and `‖b‖` are at most `‖c + b‖`. -/
theorem addMap_proper
    (L M : (IndexingSet.univ : IndexingSet U)) (hLM : L.1 ≤ M.1)
    (S : Set ↥(L.1ᗮ)) (_ : IsClosed S) (hS : IsCompact S) :
    ∃ (A : Set ↥(M.1ᗮ)) (B : Set ↥(M.1 ⊓ L.1ᗮ)),
      IsClosed A ∧ IsCompact A ∧ IsClosed B ∧ IsCompact B ∧
        addMap L M hLM ⁻¹' S ⊆ A ×ˢ B := by
  obtain ⟨r, hr⟩ := hS.isBounded.subset_closedBall 0
  refine ⟨Metric.closedBall 0 r, Metric.closedBall 0 r,
    Metric.isClosed_closedBall, isCompact_closedBall _ _,
    Metric.isClosed_closedBall, isCompact_closedBall _ _, ?_⟩
  rintro ⟨b, c⟩ hbc
  have hbound : ‖(c : U) + b‖ ≤ r := by
    have hball := hr hbc
    rwa [mem_closedBall_zero_iff] at hball
  have hpyth :
      ‖(c : U) + b‖ * ‖(c : U) + b‖ = ‖(c : U)‖ * ‖(c : U)‖ + ‖(b : U)‖ * ‖(b : U)‖ := by
    apply norm_add_sq_eq_norm_sq_add_norm_sq_real
    exact Submodule.inner_right_of_mem_orthogonal c.2.1 b.2
  have hsum₀ := norm_nonneg ((c : U) + b)
  have hc₀ := norm_nonneg (c : U)
  have hb₀ := norm_nonneg (b : U)
  have hc : ‖(c : U)‖ ≤ ‖(c : U) + b‖ := by
    nlinarith [mul_self_nonneg ‖(b : U)‖]
  have hb : ‖(b : U)‖ ≤ ‖(c : U) + b‖ := by
    nlinarith [mul_self_nonneg ‖(c : U)‖]
  refine Set.mem_prod.2 ?_
  simp only [mem_closedBall_zero_iff, Submodule.coe_norm]
  exact ⟨hb.trans hbound, hc.trans hbound⟩

/-- The map `ρ_{L,M} : S^{U-M} ∧ S^{M-L} → S^{U-L}` induced by the sum `(b, c) ↦ c + b`. -/
def sphereAdd
    (L M : (IndexingSet.univ : IndexingSet U)) (hLM : L.1 ≤ M.1) :
    C(OnePoint ↥(M.1ᗮ) × OnePoint ↥(M.1 ⊓ L.1ᗮ), OnePoint ↥(L.1ᗮ)) :=
  ⟨smashExt (addMap L M hLM),
    continuous_smashExt (continuous_addMap L M hLM) (addMap_proper L M hLM)⟩

/-- `ρ_{L,M}` is surjective, by the orthogonal decomposition `w = P_M w + (w - P_M w)`. -/
theorem surjective_sphereAdd
    (L M : (IndexingSet.univ : IndexingSet U)) (hLM : L.1 ≤ M.1) :
    Function.Surjective (sphereAdd L M hLM) := by
  intro t
  cases t using OnePoint.rec with
  | infty => exact ⟨(∞, ∞), rfl⟩
  | coe w =>
    obtain ⟨c, hcM, b, hbM, hw⟩ := M.1.exists_add_mem_mem_orthogonal (w : U)
    have hcL : c ∈ L.1ᗮ := by
      rw [eq_sub_of_add_eq hw.symm]
      exact sub_mem w.2 (Submodule.orthogonal_le hLM hbM)
    exact ⟨((⟨b, hbM⟩ : ↥(M.1ᗮ)), (⟨c, hcM, hcL⟩ : ↥(M.1 ⊓ L.1ᗮ))),
      congrArg OnePoint.some (Subtype.ext hw.symm)⟩

/-- `ρ_{L,M}` is a quotient map, being a continuous surjection from a compact space onto a
Hausdorff one. -/
theorem isQuotientMap_sphereAdd
    (L M : (IndexingSet.univ : IndexingSet U)) (hLM : L.1 ≤ M.1) :
    IsQuotientMap (sphereAdd L M hLM) := by
  have hρ := (sphereAdd L M hLM).continuous
  exact hρ.isClosedMap.isQuotientMap hρ (surjective_sphereAdd L M hLM)

variable (U U') in
/-- The member `E_L = S^{U-L}` of the family, regarded as a spectrum over the zero-dimensional
universe `U'`. -/
def sphereSpectrum
    (L : (IndexingSet.univ : IndexingSet U)) :
    Spectrum.{w₂, w₁}
      (IndexingSet.univ : IndexingSet U') :=
  zeroDimSpectrum (∞ : OnePoint ↥(L.1ᗮ))

/-- The addition `ρ_{L,M}`, packaged as a pairing `(E_M ∧ S^{M-L})_pre → E_L`. -/
def sphereRho
    (L M : (IndexingSet.univ : IndexingSet U)) (hLM : L.1 ≤ M.1) :
    SpacePairingHom
      (sphereSpectrum U U' M).obj
      (∞ : OnePoint ↥(M.1 ⊓ L.1ᗮ))
      (sphereSpectrum U U' L).obj where
  map _ := sphereAdd L M hLM
  map_base_left _ _ := rfl
  map_base_right _ s := by
    induction s using OnePoint.rec with
    | infty => rfl
    | coe _ => rfl
  map_structureMap _ _ _ z t := by
    obtain ⟨s, m⟩ := z
    induction m using OnePoint.rec with
    | coe _ => rfl
    | infty => induction t using OnePoint.rec <;> rfl

variable (U U') in
/-- The spheres `L ↦ S^{U-L}` assembled into an object of `S(U'; U)`, with structure
`ρ_{L,M}(b, a) = a + b`. -/
def sphereFamily :
    SpectrumFamily.{w₁, w₂, w₁} U U' where
  spectrum := sphereSpectrum U U'
  rho := sphereRho
  rho_universal L M hLM Y g := by
    have hquot := isQuotientMap_sphereAdd L M hLM
    -- every pairing is constant on the wedge, hence descends along the addition
    have hfac : ∀ N, Function.FactorsThrough (g.map N) (sphereAdd L M hLM) := fun N =>
      factorsThrough_smashExt (injective_addMap L M hLM) (fun z => g.map N z) (Y.obj.base N) (by
        rintro ⟨s, t⟩ (hs | ht)
        · obtain rfl : s = ∞ := hs
          exact g.map_base_left N t
        · obtain rfl : t = ∞ := ht
          exact g.map_base_right N s)
    have hlift : ∀ N z, hquot.lift (g.map N) (hfac N) (sphereAdd L M hLM z) = g.map N z :=
      fun N z => DFunLike.congr_fun (hquot.lift_comp (g.map N) (hfac N)) z
    let G : Prespectrum.Hom (sphereSpectrum U U' L).obj Y.obj :=
      { map := fun N => hquot.lift (g.map N) (hfac N)
        map_base := fun N => (hlift N (∞, ∞)).trans (g.map_base_left N ∞)
        map_structureMap := fun N N' hN r => by
          obtain ⟨d, t⟩ := r
          obtain ⟨z, rfl⟩ := surjective_sphereAdd L M hLM d
          induction t using OnePoint.rec with
          | coe t =>
            exact (hlift N' z).trans
              ((g.map_structureMap N N' hN (z.1, OnePoint.some t) z.2).trans
                (congrArg (fun y => Y.obj.structureMap N N' hN (y, OnePoint.some t))
                  (hlift N z).symm))
          | infty =>
            exact (hlift N' (∞, ∞)).trans ((g.map_base_left N' ∞).trans
              (Y.obj.structureMap_infty N N' hN _).symm) }
    refine ⟨ObjectProperty.homMk G, fun N => hquot.lift_comp (g.map N) (hfac N),
      fun k hk => ?_⟩
    refine ObjectProperty.hom_ext _
      (Prespectrum.Hom.ext (funext fun N => ContinuousMap.ext fun d => ?_))
    obtain ⟨z, rfl⟩ := surjective_sphereAdd L M hLM d
    exact (DFunLike.congr_fun (hk N) z).trans (hlift N z).symm
  rho_self L _ s := by
    induction s using OnePoint.rec with
    | coe w => exact congrArg OnePoint.some (Subtype.ext (zero_add (w : U)))
    | infty => rfl
  rho_trans _ _ _ _ _ _ s a b := by
    induction s using OnePoint.rec with
    | coe w => exact congrArg OnePoint.some (Subtype.ext (add_assoc (a : U) b w).symm)
    | infty => rfl

end Family

/-- The family `V ↦ S^{ℝ-V}` in `S(ℝ⁰; ℝ)`. Its members are `E_0 = S¹` and `E_ℝ = S⁰`, and
`ρ_{0,ℝ} : S⁰ ∧ S¹ → S¹` is `(b, a) ↦ a + b`. It is an object of the category in §2 of the source
(EKMM, Rings, modules, and algebras, p. 226), where an object assigns a spectrum to every indexing
space. The example is ours and is degenerate, since `0` is the sole indexing space of the
zero-dimensional `U' = ℝ⁰`. Witness: uncited. -/
def lineFamily :
    SpectrumFamily.{0, 0, 0} ℝ RealZero :=
  sphereFamily ℝ RealZero

/-- The identity of the family `V ↦ S^{ℝ-V}`, as a morphism of `S(ℝ⁰; ℝ)`, the category in §2 of
the source (Rings, modules, and algebras, by EKMM, p. 226). This example is ours and is
degenerate, being an identity. Witness: uncited. -/
def lineFamilyId :
    SpectrumFamily.Hom lineFamily lineFamily :=
  ⟨fun _ => 𝟙 _,
    fun _ _ _ _ _ => rfl⟩

section Cofree

variable {U : Type}
  [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U]

/-- The whole space `U`, as the largest finite-dimensional indexing space. -/
def topIdx :
    (IndexingSet.univ : IndexingSet U) :=
  ⟨⊤,
    show FiniteDimensional ℝ (⊤ : Submodule ℝ U) from
      inferInstance⟩

/-- `topIdx` contains every indexing space. -/
theorem le_topIdx
    (L : (IndexingSet.univ : IndexingSet U)) :
    L.1 ≤ (topIdx : IndexingSet.univ (U := U)).1 := by
  exact le_top

/-- The orthogonal complement of `U` in itself is zero. -/
instance subsingleton_topIdx_orthogonal :
    Subsingleton ↥((topIdx : IndexingSet.univ (U := U)).1ᗮ) := by
  have hzero : ∀ w : ↥((topIdx : IndexingSet.univ (U := U)).1ᗮ), (w : U) = 0 := by
    intro w
    have hw : (w : U) ∈ (⊤ : Submodule ℝ U)ᗮ := w.2
    rw [Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hw
    exact hw
  exact ⟨fun w w' => Subtype.ext ((hzero w).trans (hzero w').symm)⟩

/-- The sphere `S^{U-U} = S⁰` carries the discrete topology. -/
instance discrete_topIdx_sphere :
    DiscreteTopology
      (OnePoint ↥((topIdx : IndexingSet.univ (U := U)).1ᗮ)) := by
  have hfin : Finite
    (OnePoint ↥((topIdx : IndexingSet.univ (U := U)).1ᗮ)) := inferInstanceAs (Finite (Option _))
  infer_instance

/-- The addition `ρ_{L,M}` sends `(s, ∞)` to `∞`. -/
theorem sphereAdd_infty_right
    (L M : (IndexingSet.univ : IndexingSet U)) (hLM : L.1 ≤ M.1)
    (s : OnePoint ↥(M.1ᗮ)) :
    sphereAdd L M hLM (s, ∞) = ∞ := by
  induction s using OnePoint.rec <;> rfl

variable {T : Type}
  [TopologicalSpace T]
  (pt : T)

/-- The uncurried structure map `((g, a), b) ↦ g(b + a)`. -/
def cofreeAux
    (L M : (IndexingSet.univ : IndexingSet U)) (hLM : L.1 ≤ M.1) :
    C((ContinuousMap.BasedMap (∞ : OnePoint ↥(L.1ᗮ)) pt ×
        OnePoint ↥(M.1 ⊓ L.1ᗮ)) × OnePoint ↥(M.1ᗮ), T) :=
  ⟨fun z => z.1.1.1 (sphereAdd L M hLM (z.2, z.1.2)),
    continuous_eval.comp <|
      (continuous_subtype_val.comp <| continuous_fst.comp continuous_fst).prodMk <|
        (sphereAdd L M hLM).continuous.comp <|
          continuous_snd.prodMk <| continuous_snd.comp continuous_fst⟩

variable (U) in
/-- The prespectrum with levels `map_*(S^{U-L}, T)` and structure maps
`i_{L,M}(g, a) = g(- + a)`. -/
def cofreePre :
    Prespectrum.{0, 0}
      (IndexingSet.univ : IndexingSet U) where
  space L := ContinuousMap.BasedMap (∞ : OnePoint ↥(L.1ᗮ)) pt
  base _ := ⟨ContinuousMap.const _ pt, rfl⟩
  structureMap L M hLM := ⟨fun z => ⟨(cofreeAux pt L M hLM).curry z, z.1.2⟩,
    (cofreeAux pt L M hLM).curry.continuous.subtype_mk _⟩
  structureMap_base _ _ _ _ :=
    Subtype.ext <| ContinuousMap.ext fun _ => rfl
  structureMap_infty L M hLM g := Subtype.ext (ContinuousMap.ext fun s => by
    show g.1 (sphereAdd L M hLM (s, ∞)) = pt
    rw [sphereAdd_infty_right]
    exact g.2)
  structureMap_self L g := Subtype.ext (ContinuousMap.ext fun s => by
    show g.1 (sphereAdd L L le_rfl (s, OnePoint.some 0)) = g.1 s
    induction s using OnePoint.rec with
    | coe w => exact congrArg g.1 (congrArg OnePoint.some (Subtype.ext (zero_add (w : U))))
    | infty => rfl)
  structureMap_trans _ _ _ _ _ g a b := Subtype.ext (ContinuousMap.ext fun s => by
    induction s using OnePoint.rec with
    | coe w =>
      exact congrArg g.1 (congrArg OnePoint.some (Subtype.ext (add_assoc (a : U) b w).symm))
    | infty => rfl)

/-- The uncurried form `(b, a) ↦ σ(a)(b)` of `σ`. -/
def cofreeInvAux
    (L M : (IndexingSet.univ : IndexingSet U)) (_hLM : L.1 ≤ M.1)
    (σ : ContinuousMap.BasedMap (∞ : OnePoint ↥(M.1 ⊓ L.1ᗮ)) ((cofreePre U pt).base M)) :
    C(OnePoint ↥(M.1ᗮ) × OnePoint ↥(M.1 ⊓ L.1ᗮ), T) :=
  ⟨fun z => (σ.1 z.2).1 z.1,
    continuous_eval.comp <|
      (continuous_subtype_val.comp <| σ.1.continuous.comp continuous_snd).prodMk
        continuous_fst⟩

/-- The map `(b, a) ↦ σ(a)(b)` descends along the addition `S^{U-M} ∧ S^{M-L} → S^{U-L}`. -/
theorem cofreeInvAux_factors
    (L M : (IndexingSet.univ : IndexingSet U)) (hLM : L.1 ≤ M.1)
    (σ : ContinuousMap.BasedMap (∞ : OnePoint ↥(M.1 ⊓ L.1ᗮ)) ((cofreePre U pt).base M)) :
    Function.FactorsThrough (cofreeInvAux pt L M hLM σ) (sphereAdd L M hLM) :=
  factorsThrough_smashExt (injective_addMap L M hLM) (fun z => cofreeInvAux pt L M hLM σ z) pt (by
    rintro ⟨s, t⟩ (hs | ht)
    · obtain rfl : s = ∞ := hs
      exact (σ.1 t).2
    · obtain rfl : t = ∞ := ht
      exact congrArg (fun r : (cofreePre U pt).space M => r.1 s) σ.2)

/-- The map inverse to `î_{L,M}`, taking `σ` to `b + a ↦ σ(a)(b)`. -/
def cofreeInv
    (L M : (IndexingSet.univ : IndexingSet U)) (hLM : L.1 ≤ M.1)
    (σ : ContinuousMap.BasedMap (∞ : OnePoint ↥(M.1 ⊓ L.1ᗮ)) ((cofreePre U pt).base M)) :
    (cofreePre U pt).space L :=
  ⟨(isQuotientMap_sphereAdd L M hLM).lift _ (cofreeInvAux_factors pt L M hLM σ),
    (DFunLike.congr_fun ((isQuotientMap_sphereAdd L M hLM).lift_comp _
      (cofreeInvAux_factors pt L M hLM σ)) (∞, ∞)).trans (σ.1 ∞).2⟩

/-- The defining formula of the inverse: `cofreeInv σ` takes the value `σ(a)(b)` at `b + a`. -/
theorem cofreeInv_apply
    (L M : (IndexingSet.univ : IndexingSet U)) (hLM : L.1 ≤ M.1)
    (σ : ContinuousMap.BasedMap (∞ : OnePoint ↥(M.1 ⊓ L.1ᗮ)) ((cofreePre U pt).base M))
    (z) :
    (cofreeInv pt L M hLM σ).1 (sphereAdd L M hLM z) = (σ.1 z.2).1 z.1 := by
  have hlift :=
    (isQuotientMap_sphereAdd L M hLM).lift_comp _ (cofreeInvAux_factors pt L M hLM σ)
  exact DFunLike.congr_fun hlift z

/-- The inverse `cofreeInv` depends continuously on the based map. -/
theorem continuous_cofreeInv
    (L M : (IndexingSet.univ : IndexingSet U)) (hLM : L.1 ≤ M.1) :
    Continuous (cofreeInv pt L M hLM) := by
  refine Continuous.subtype_mk
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  -- the product of the identity with the addition is again a quotient map, being proper
  have hquot : IsQuotientMap (Prod.map id (sphereAdd L M hLM) :
      ContinuousMap.BasedMap (∞ : OnePoint ↥(M.1 ⊓ L.1ᗮ)) ((cofreePre U pt).base M) ×
        (OnePoint ↥(M.1ᗮ) × OnePoint ↥(M.1 ⊓ L.1ᗮ)) → _ × OnePoint ↥(L.1ᗮ)) :=
    (isProperMap_id.prodMap
      (sphereAdd L M hLM).continuous.isProperMap).isClosedMap.isQuotientMap
        (continuous_id.prodMap (sphereAdd L M hLM).continuous)
        (Function.surjective_id.prodMap (surjective_sphereAdd L M hLM))
  rw [hquot.continuous_iff]
  exact (continuous_eval.comp <|
    (continuous_subtype_val.comp <| continuous_eval.comp <|
      (continuous_subtype_val.comp continuous_fst).prodMk <|
        continuous_snd.comp continuous_snd).prodMk <|
      continuous_fst.comp continuous_snd).congr
    fun z => (cofreeInv_apply pt L M hLM z.1 z.2).symm

/-- Every `î_{L,M}` of `L ↦ map_*(S^{U-L}, T)` is a homeomorphism, so this prespectrum is a
spectrum. -/
theorem cofreePre_isSpectrum :
    (cofreePre U pt).IsSpectrum := by
  intro L M hLM
  let e : (cofreePre U pt).space L ≃ₜ
      ContinuousMap.BasedMap (∞ : OnePoint ↥(M.1 ⊓ L.1ᗮ)) ((cofreePre U pt).base M) :=
    { toFun := (cofreePre U pt).adjointStructureMap L M hLM
      invFun := cofreeInv pt L M hLM
      left_inv := by
        intro g
        refine Subtype.ext (ContinuousMap.ext fun d => ?_)
        obtain ⟨z, rfl⟩ := surjective_sphereAdd L M hLM d
        exact cofreeInv_apply pt L M hLM _ z
      right_inv := by
        intro σ
        refine Subtype.ext (ContinuousMap.ext fun t => Subtype.ext (ContinuousMap.ext fun s => ?_))
        exact cofreeInv_apply pt L M hLM σ (s, t)
      continuous_toFun :=
        ((cofreePre U pt).structureMap L M hLM).curry.continuous.subtype_mk _
      continuous_invFun := continuous_cofreeInv pt L M hLM }
  exact e.isHomeomorph

variable (U) in
/-- The spectrum whose level at `L` is `Ω^{U-L} T = map_*(S^{U-L}, T)`; at the top it is `T`. -/
def cofreeSpectrum :
    Spectrum.{0, 0}
      (IndexingSet.univ : IndexingSet U) :=
  ⟨cofreePre U pt, cofreePre_isSpectrum pt⟩

/-- The map `map_*(S^{U-U}, T) → T` evaluating at the point `0` of `S⁰`. -/
def ev0 :
    C((cofreePre U pt).space topIdx, T) :=
  ⟨fun r => r.1 (OnePoint.some 0), (continuous_eval_const _).comp continuous_subtype_val⟩

variable (U) in
/-- The map `T → map_*(S^{U-U}, T)` inverse to `ev0`. -/
def topEmb :
    C(T, (cofreePre U pt).space topIdx) :=
  ⟨fun y => ⟨⟨fun s => s.elim pt fun _ => y, continuous_of_discreteTopology⟩, rfl⟩,
    (ContinuousMap.curry ⟨fun z : T × OnePoint ↥((topIdx : IndexingSet.univ (U := U)).1ᗮ) =>
      z.2.elim pt fun _ => z.1, continuous_prod_of_discrete_right.2 fun s => by
        induction s using OnePoint.rec with
        | coe _ => exact continuous_id
        | infty => exact continuous_const⟩).continuous.subtype_mk _⟩

/-- Evaluating at `0` and then applying `topEmb` gives back the original based map. -/
theorem topEmb_ev0 (r : (cofreePre U pt).space topIdx) :
    topEmb U pt (ev0 pt r) = r := by
  refine Subtype.ext (ContinuousMap.ext fun s => ?_)
  induction s using OnePoint.rec with
  | infty => exact r.2.symm
  | coe w =>
    rw [Subsingleton.elim w 0]
    rfl

end Cofree

section TopLift

variable {U : Type}
  [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U]
  {X : Prespectrum.{0, 0}
    (IndexingSet.univ : IndexingSet U)}
  {Y : Spectrum.{0, 0}
    (IndexingSet.univ : IndexingSet U)}

/-- For finite-dimensional `U`, a map into a spectrum is determined by its top level. -/
theorem hom_ext_top {f f' : X ⟶ Y.obj}
    (htop : ∀ x, f.map topIdx x = f'.map topIdx x) :
    f = f' := by
  refine Prespectrum.Hom.ext (funext fun L => ContinuousMap.ext fun x => ?_)
  refine (Y.property L topIdx (le_topIdx _)).injective (Subtype.ext (ContinuousMap.ext fun s => ?_))
  show Y.obj.structureMap L topIdx (le_topIdx _) (f.map L x, s) =
    Y.obj.structureMap L topIdx (le_topIdx _) (f'.map L x, s)
  have hf := f.map_structureMap L topIdx (le_topIdx L) (x, s)
  have hf' := f'.map_structureMap L topIdx (le_topIdx L) (x, s)
  exact hf.symm.trans ((htop _).trans hf')

variable
  (k : C(X.space topIdx, Y.obj.space topIdx))
  (hk : k (X.base topIdx) = Y.obj.base topIdx)

/-- `topLift` at level `L`, namely the composite
`(î^Y_{L,U})⁻¹ ∘ Ω^{U-L}k ∘ î^X_{L,U}`. -/
def topLiftMap
    (L : (IndexingSet.univ : IndexingSet U)) :
    C(X.space L, Y.obj.space L) :=
  ⟨fun x => ((Y.property L topIdx (le_topIdx _)).homeomorph).symm
      ⟨k.comp (X.adjointStructureMap L topIdx (le_topIdx _) x).1,
        (congrArg k (X.structureMap_infty L topIdx (le_topIdx _) x)).trans hk⟩,
    ((Y.property L topIdx (le_topIdx _)).homeomorph).symm.continuous.comp <|
      ((ContinuousMap.continuous_postcomp k).comp
        (X.structureMap L topIdx (le_topIdx _)).curry.continuous).subtype_mk _⟩

/-- The characterizing equation `î_{L,U}(topLiftMap k L x, s) = k(i_{L,U}(x, s))`. -/
theorem topLiftMap_spec
    (L : (IndexingSet.univ : IndexingSet U)) (x : X.space L) (s) :
    Y.obj.structureMap L topIdx (le_topIdx _) (topLiftMap k hk L x, s) =
      k (X.structureMap L topIdx (le_topIdx _) (x, s)) :=
  congrArg (fun r => r.1 s) (((Y.property L topIdx (le_topIdx _)).homeomorph).apply_symm_apply _)

/-- The map `topLiftMap k` sends base points to base points. -/
theorem topLiftMap_base
    (L : (IndexingSet.univ : IndexingSet U)) :
    topLiftMap k hk L (X.base L) =
      Y.obj.base L := by
  refine (Y.property L topIdx (le_topIdx _)).injective <| Subtype.ext <|
    ContinuousMap.ext fun s => ?_
  have hspec := topLiftMap_spec k hk L (X.base L) s
  have hX := congrArg k (X.structureMap_base L topIdx (le_topIdx _) s)
  have hY := Y.obj.structureMap_base L topIdx (le_topIdx _) s
  exact (hspec.trans (hX.trans hk)).trans hY.symm

/-- The extension of `k` from the top level to a map `X → Y`. -/
def topLift : X ⟶ Y.obj where
  map := topLiftMap k hk
  map_base := topLiftMap_base k hk
  map_structureMap L M hLM := by
    rintro ⟨x, a⟩
    refine (Y.property M topIdx (le_topIdx _)).injective <| Subtype.ext <|
      ContinuousMap.ext fun b => ?_
    suffices hs : k (X.structureMap M topIdx (le_topIdx _) (X.structureMap L M hLM (x, a), b)) =
        Y.obj.structureMap M topIdx (le_topIdx _)
          (Y.obj.structureMap L M hLM (topLiftMap k hk L x, a), b) from
      (topLiftMap_spec k hk M (X.structureMap L M hLM (x, a)) b).trans hs
    induction b using OnePoint.rec with
    | infty =>
      rw [Y.obj.structureMap_infty, X.structureMap_infty, hk]
    | coe w =>
      induction a using OnePoint.rec with
      | infty =>
        rw [Y.obj.structureMap_infty, Y.obj.structureMap_base,
          X.structureMap_infty, X.structureMap_base, hk]
      | coe v =>
        rw [Y.obj.structureMap_trans, X.structureMap_trans]
        exact (topLiftMap_spec k hk L x _).symm

/-- On the top level, `topLift k` is `k` itself. -/
theorem topLift_top
    (y : X.space topIdx) :
    (topLift k hk).map topIdx y = k y := by
  have hspec := topLiftMap_spec k hk topIdx y (OnePoint.some 0)
  have hself := congrArg k (X.structureMap_self topIdx y)
  exact (Y.obj.structureMap_self topIdx _).symm.trans (hspec.trans hself)

end TopLift

section ShiftDesuspension

variable {U : Type}
  [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U]

/-- The sphere `S⁰` has the discrete topology. -/
instance discrete_sphereZero :
    DiscreteTopology (Sphere 0) := by
  have hfin : Finite (Sphere 0) := inferInstanceAs (Finite (Option _))
  infer_instance

/-- The map sending `p` to the translation `b ↦ b + p` in `map_*(S^{U-L}, S^{U-A})`. -/
def sdLevel
    (A L : (IndexingSet.univ : IndexingSet U)) (hAL : A.1 ≤ L.1) :
    C(OnePoint ↥(L.1 ⊓ A.1ᗮ),
      (cofreePre U (∞ : OnePoint ↥(A.1ᗮ))).space L) :=
  ⟨fun p => ⟨((sphereAdd A L hAL).comp ContinuousMap.prodSwap).curry p, rfl⟩,
    ((sphereAdd A L hAL).comp
      ContinuousMap.prodSwap).curry.continuous.subtype_mk _⟩

/-- `sdLevel A L hAL` sends `∞` to the base point. -/
theorem sdLevel_infty
    (A L : (IndexingSet.univ : IndexingSet U)) (hAL : A.1 ≤ L.1) :
    sdLevel A L hAL ∞ = (cofreePre U (∞ : OnePoint ↥(A.1ᗮ))).base L := by
  refine Subtype.ext <| ContinuousMap.ext fun b => ?_
  exact sphereAdd_infty_right A L hAL b

/-- The unit of `Σ^∞_A S⁰`: `η_L(p, x)` is `b ↦ b + p` when `x ≠ ∞`, and `*` when `x = ∞`. -/
def sdUnit
    (A : (IndexingSet.univ : IndexingSet U)) :
    ShiftDesuspensionHom A (∞ : Sphere 0)
      (cofreePre U (∞ : OnePoint ↥(A.1ᗮ))) where
  map L hAL :=
    ⟨fun z => z.2.elim
        ((cofreePre U (∞ : OnePoint ↥(A.1ᗮ))).base L) fun _ => sdLevel A L hAL z.1,
      continuous_prod_of_discrete_right.2 fun t => by
        induction t using OnePoint.rec with
        | coe _ => exact (sdLevel A L hAL).continuous
        | infty => exact continuous_const⟩
  map_infty L hAL t := by
    induction t using OnePoint.rec with
    | infty => rfl
    | coe _ => exact sdLevel_infty A L hAL
  map_base _ _ _ := rfl
  map_structureMap L M hAL hLM v w t := by
    induction t using OnePoint.rec with
    | coe _ =>
      refine Subtype.ext (ContinuousMap.ext fun s => ?_)
      induction s using OnePoint.rec with
      | infty => rfl
      | coe b => exact congrArg OnePoint.some (Subtype.ext (add_assoc (v : U) w b))
    | infty =>
      exact ((cofreePre U (∞ : OnePoint ↥(A.1ᗮ))).structureMap_base L M hLM _).symm

/-- The point of `S⁰` other than the base point. -/
def sZeroOne : Sphere 0 :=
  OnePoint.some 0

/-- Via `sdUnit`, the spectrum whose top level is `S^{U-A}` is a model of `Σ^∞_A S⁰`. -/
theorem sdUnit_universal
    (A : (IndexingSet.univ : IndexingSet U))
    (Y : Spectrum.{0, 0}
      (IndexingSet.univ : IndexingSet U))
    (θ : ShiftDesuspensionHom A (∞ : Sphere 0) Y.obj) :
    ∃! f : cofreeSpectrum U (∞ : OnePoint ↥(A.1ᗮ)) ⟶ Y,
      ∀ L hAL, (f.hom.map L).comp ((sdUnit A).map L hAL) = θ.map L hAL := by
  -- every point of the top level comes from the unit or is the base point
  have hcover : ∀ r : (cofreePre U (∞ : OnePoint ↥(A.1ᗮ))).space topIdx,
      (∃ p, r = sdLevel A topIdx (le_topIdx A) p) ∨
        r = (cofreePre U (∞ : OnePoint ↥(A.1ᗮ))).base topIdx := by
    intro r
    obtain ⟨t, rfl⟩ : ∃ t, topEmb U (∞ : OnePoint ↥(A.1ᗮ)) t = r :=
      ⟨ev0 _ r, topEmb_ev0 _ r⟩
    induction t using OnePoint.rec with
    | infty =>
      refine Or.inr (Subtype.ext (ContinuousMap.ext fun s => ?_))
      induction s using OnePoint.rec <;> rfl
    | coe w =>
      refine Or.inl ⟨OnePoint.some ⟨w, Submodule.mem_top, w.2⟩,
        Subtype.ext (ContinuousMap.ext fun s => ?_)⟩
      induction s using OnePoint.rec with
      | infty => rfl
      | coe v =>
        rw [Subsingleton.elim v 0]
        exact congrArg OnePoint.some (Subtype.ext (add_zero (w : U)).symm)
  -- the top level of `θ`, descended along the addition map
  let F : C(
      OnePoint ↥((topIdx : IndexingSet.univ (U := U)).1ᗮ) ×
        OnePoint ↥((topIdx : IndexingSet.univ (U := U)).1 ⊓ A.1ᗮ),
      Y.obj.space topIdx) :=
    ⟨fun z => z.1.elim (Y.obj.base topIdx) fun _ =>
        θ.map topIdx (le_topIdx A) (z.2, sZeroOne),
      continuous_prod_of_discrete_left.2 fun s => by
        induction s using OnePoint.rec with
        | coe _ =>
          exact (θ.map topIdx (le_topIdx A)).continuous.comp <|
            continuous_id.prodMk continuous_const
        | infty => exact continuous_const⟩
  have hF : Function.FactorsThrough F
      (sphereAdd A topIdx (le_topIdx A)) :=
    factorsThrough_smashExt (injective_addMap A topIdx (le_topIdx A)) (fun z => F z)
      (Y.obj.base topIdx) (by
        rintro ⟨s, t⟩ (hs | ht)
        · obtain rfl : s = ∞ := hs
          rfl
        · obtain rfl : t = ∞ := ht
          induction s using OnePoint.rec with
          | coe _ => exact θ.map_infty topIdx (le_topIdx A) sZeroOne
          | infty => rfl)
  have hquot := isQuotientMap_sphereAdd A topIdx (le_topIdx A)
  have hlift : ∀ z, hquot.lift F hF (sphereAdd A topIdx (le_topIdx A) z) = F z :=
    fun z => DFunLike.congr_fun (hquot.lift_comp F hF) z
  let κ := (hquot.lift F hF).comp <|
    ev0 (U := U) (∞ : OnePoint ↥(A.1ᗮ))
  have hκ :
      κ ((cofreePre U (∞ : OnePoint ↥(A.1ᗮ))).base topIdx) =
        Y.obj.base topIdx :=
    hlift (∞, ∞)
  let f : cofreeSpectrum U (∞ : OnePoint ↥(A.1ᗮ)) ⟶ Y :=
    ObjectProperty.homMk (topLift κ hκ)
  have hf : ∀ L hAL,
      (f.hom.map L).comp ((sdUnit A).map L hAL) = θ.map L hAL := by
    intro L hAL
    refine ContinuousMap.ext ?_
    rintro ⟨t, d⟩
    induction d using OnePoint.rec with
    | infty =>
      exact (topLiftMap_base κ hκ L).trans (θ.map_base L hAL t).symm
    | coe d₀ =>
      obtain rfl : d₀ = 0 := Subsingleton.elim d₀ 0
      refine (Y.property L topIdx (le_topIdx _)).injective <| Subtype.ext <|
        ContinuousMap.ext fun s => ?_
      show Y.obj.structureMap L topIdx (le_topIdx _) (topLiftMap κ hκ L (sdLevel A L hAL t), s) =
        Y.obj.structureMap L topIdx (le_topIdx _) (θ.map L hAL (t, sZeroOne), s)
      rw [topLiftMap_spec]
      induction s using OnePoint.rec with
      | infty =>
        rw [(cofreePre U _).structureMap_infty, hκ,
          Y.obj.structureMap_infty]
      | coe w =>
        induction t using OnePoint.rec with
        | infty =>
          rw [sdLevel_infty, (cofreePre U _).structureMap_base,
            hκ, θ.map_infty, Y.obj.structureMap_base]
        | coe v =>
          rw [← θ.map_structureMap]
          refine (congrArg (hquot.lift F hF) ?_).trans (hlift (OnePoint.some 0, OnePoint.some
            ⟨(v : U) + w, add_mem ((le_topIdx L) v.2.1) w.2.1,
              add_mem v.2.2 (Submodule.orthogonal_le hAL w.2.2)⟩))
          exact congrArg OnePoint.some <| Subtype.ext <| by
            show (v : U) + ((w : U) + 0) = ((v : U) + w) + 0
            exact (add_assoc (v : U) (w : U) 0).symm
  refine ⟨f, hf, fun ψ hψ => ?_⟩
  refine ObjectProperty.hom_ext _ <| hom_ext_top fun r => ?_
  rcases hcover r with ⟨t, rfl⟩ | rfl
  · have hleft := DFunLike.congr_fun (hψ topIdx (le_topIdx A)) (t, sZeroOne)
    have hright := DFunLike.congr_fun (hf topIdx (le_topIdx A)) (t, sZeroOne)
    exact hleft.trans hright.symm
  · exact (ψ.hom.map_base topIdx).trans (topLiftMap_base κ hκ topIdx).symm

end ShiftDesuspension

section Smash2

variable {U : Type}
  [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U]
  {S R : Type}
  [TopologicalSpace S] [TopologicalSpace R]
  (s₀ : S) (r₀ : R)
  {E : Type} [TopologicalSpace E]
  (μ : C(S × OnePoint E, R))
  (hleft : ∀ a, μ (s₀, a) = r₀)
  (hright : ∀ y, μ (y, ∞) = r₀)

/-- `topEmb` preserves base points. -/
theorem topEmb_base :
    topEmb U s₀ s₀ = (cofreePre U s₀).base topIdx := by
  refine Subtype.ext (ContinuousMap.ext fun s => ?_)
  induction s using OnePoint.rec <;> rfl

/-- The uncurried form `((g, a), b) ↦ μ(g(b), a)` of the levels of `cofreeSmash`. -/
def cofreeSmashAux
    (L : (IndexingSet.univ : IndexingSet U)) :
    C(((cofreePre U s₀).space L × OnePoint E) ×
      OnePoint ↥(L.1ᗮ), R) :=
  ⟨fun z => μ (z.1.1.1 z.2, z.1.2),
    μ.continuous.comp <| (continuous_eval.comp <|
      (continuous_subtype_val.comp <| continuous_fst.comp continuous_fst).prodMk
        continuous_snd).prodMk <| continuous_snd.comp continuous_fst⟩

/-- The pairing `(E' ∧ S)_pre → E` given on each level by `(g, a) ↦ μ(g(-), a)`. -/
def cofreeSmash :
    SpacePairingHom (cofreePre U s₀) (∞ : OnePoint E)
      (cofreePre U r₀) where
  map L := ⟨fun z => ⟨(cofreeSmashAux s₀ μ L).curry z,
      (congrArg (fun y => μ (y, z.2)) z.1.2).trans (hleft _)⟩,
    (cofreeSmashAux s₀ μ L).curry.continuous.subtype_mk _⟩
  map_base_left _ a := Subtype.ext (ContinuousMap.ext fun _ => hleft a)
  map_base_right _ _ :=
    Subtype.ext <| ContinuousMap.ext fun _ => hright _
  map_structureMap _ _ _ _ _ := rfl

/-- Suppose `μ : S × E⁺ → R` is a quotient map which collapses the wedge and nothing else. Then
`cofreeSmash` makes the spectrum with top level `R` the smash product with `E⁺` of the spectrum
with top level `S`. -/
theorem cofreeSmash_universal
    (hquot : IsQuotientMap μ)
    (hfactor : ∀ {Q : Type} (j : S × OnePoint E → Q) (c : Q),
      (∀ z : S × OnePoint E, (z.1 = s₀ ∨ z.2 = ∞) → j z = c) →
        Function.FactorsThrough j μ)
    (Y : Spectrum.{0, 0}
      (IndexingSet.univ : IndexingSet U))
    (θ : SpacePairingHom (cofreePre U s₀) (∞ : OnePoint E) Y.obj) :
    ∃! f : cofreeSpectrum U r₀ ⟶ Y,
      ∀ L, (f.hom.map L).comp
        ((cofreeSmash s₀ r₀ μ hleft hright).map L) = θ.map L := by
  let D : C(S × OnePoint E, Y.obj.space topIdx) :=
    (θ.map topIdx).comp <|
      (topEmb U s₀).prodMap (ContinuousMap.id _)
  have hD : Function.FactorsThrough D μ := by
    refine hfactor D (Y.obj.base topIdx) ?_
    rintro ⟨y, a⟩ (hy | ha)
    · have hbase := (congrArg (topEmb U s₀) hy).trans (topEmb_base s₀)
      exact (congrArg (fun r => θ.map topIdx (r, a)) hbase).trans (θ.map_base_left topIdx a)
    · exact (congrArg (fun a' => θ.map topIdx (topEmb U s₀ y, a')) ha).trans
        (θ.map_base_right topIdx _)
  have hlift : ∀ z, hquot.lift D hD (μ z) = D z :=
    fun z => DFunLike.congr_fun (hquot.lift_comp D hD) z
  let κ := (hquot.lift D hD).comp <| ev0 (U := U) r₀
  have hκ : κ ((cofreePre U r₀).base topIdx) =
      Y.obj.base topIdx := by
    show hquot.lift D hD r₀ = _
    refine Eq.trans (congrArg (fun y => hquot.lift D hD y) (hright s₀).symm) ?_
    exact (hlift (s₀, ∞)).trans (θ.map_base_right topIdx _)
  let f : cofreeSpectrum U r₀ ⟶ Y :=
    ObjectProperty.homMk (topLift κ hκ)
  have hf : ∀ L, (f.hom.map L).comp
      ((cofreeSmash s₀ r₀ μ hleft hright).map L) = θ.map L := by
    intro L
    refine ContinuousMap.ext ?_
    rintro ⟨r, a⟩
    refine (Y.property L topIdx (le_topIdx _)).injective <| Subtype.ext <|
      ContinuousMap.ext fun s => ?_
    refine Eq.trans ?_ (θ.map_structureMap L topIdx (le_topIdx _) (r, s) a)
    have hdesc := hlift
      (ev0 s₀ ((cofreePre U s₀).structureMap L topIdx (le_topIdx _) (r, s)), a)
    have hemb := congrArg (fun r' => θ.map topIdx (r', a))
      (topEmb_ev0 s₀ ((cofreePre U s₀).structureMap L topIdx (le_topIdx _) (r, s)))
    refine (topLiftMap_spec κ hκ L
      ((cofreeSmash s₀ r₀ μ hleft hright).map L (r, a)) s).trans ?_
    exact hdesc.trans hemb
  refine ⟨f, hf, fun ψ hψ => ?_⟩
  refine ObjectProperty.hom_ext _ <| hom_ext_top fun r => ?_
  -- each point of the top level is in the image of the pairing
  obtain ⟨⟨y, a⟩, hya⟩ := hquot.surjective (ev0 r₀ r)
  have hr : r = (cofreeSmash s₀ r₀ μ hleft hright).map topIdx (topEmb U s₀ y, a) := by
    refine (topEmb_ev0 r₀ r).symm.trans ?_
    rw [← hya]
    refine Subtype.ext (ContinuousMap.ext fun s => ?_)
    induction s using OnePoint.rec with
    | infty => exact (hleft a).symm
    | coe _ => rfl
  rw [hr]
  have hψ' := DFunLike.congr_fun (hψ topIdx) (topEmb U s₀ y, a)
  have hf' := DFunLike.congr_fun (hf topIdx) (topEmb U s₀ y, a)
  exact hψ'.trans hf'.symm

end Smash2

section Models

variable {U : Type}
  [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U]

variable (U) in
/-- The family `E(S⁰)` for finite-dimensional `U`. Its value at `A` is `Σ^∞_A S⁰`, i.e. the
spectrum whose top level is `S^{U-A}`; the map `ρ_{A,B} : S^{U-B} ∧ S^{B-A} → S^{U-A}` is given by
addition, `(c, a) ↦ a + c`. -/
def ofSpaceSZero :
    SpectrumFamily.OfSpace.{0, 0}
      (U := U) (∞ : Sphere 0) where
  spectrum A :=
    cofreeSpectrum U (∞ : OnePoint ↥(A.1ᗮ))
  rho A B hAB :=
    cofreeSmash (∞ : OnePoint ↥(B.1ᗮ)) (∞ : OnePoint ↥(A.1ᗮ))
      (sphereAdd A B hAB) (fun _ => rfl) (sphereAdd_infty_right A B hAB)
  rho_universal A B hAB Y θ :=
    cofreeSmash_universal _ _ _ _ _ (isQuotientMap_sphereAdd A B hAB)
      (fun j c hj => factorsThrough_smashExt (injective_addMap A B hAB) j c hj) Y θ
  rho_self A _ r := by
    have step : ∀ t : OnePoint ↥(A.1ᗮ),
        sphereAdd A A le_rfl (t, OnePoint.some 0) = t := by
      intro t
      induction t using OnePoint.rec with
      | infty => rfl
      | coe c => exact congrArg OnePoint.some (Subtype.ext (zero_add (c : U)))
    refine Subtype.ext <| ContinuousMap.ext fun s => ?_
    exact step (r.1 s)
  rho_trans A B C hAB hBC _ r a b := by
    have step : ∀ t : OnePoint ↥(C.1ᗮ),
        sphereAdd A B hAB (sphereAdd B C hBC (t, OnePoint.some b), OnePoint.some a) =
          sphereAdd A C (hAB.trans hBC) (t, OnePoint.some ⟨a + b,
            add_mem (hBC a.2.1) b.2.1,
            add_mem a.2.2 (Submodule.orthogonal_le hAB b.2.2)⟩) := by
      intro t
      induction t using OnePoint.rec with
      | infty => rfl
      | coe c => exact congrArg OnePoint.some (Subtype.ext (add_assoc (a : U) b c).symm)
    refine Subtype.ext <| ContinuousMap.ext fun s => ?_
    exact step (r.1 s)
  unit A := sdUnit A
  unit_universal A := sdUnit_universal A
  rho_unit _ _ _ _ _ v a w d hw := by
    refine Subtype.ext <| ContinuousMap.ext fun s => ?_
    induction d using OnePoint.rec with
    | infty => exact rfl
    | coe _ =>
      induction s using OnePoint.rec with
      | infty => rfl
      | coe c =>
        refine congrArg OnePoint.some <| Subtype.ext ?_
        change (a : U) + ((v : U) + c) = (w : U) + c
        rw [hw]
        abel

variable {U' : Type}
  [NormedAddCommGroup U']
  [InnerProductSpace ℝ U']
  [FiniteDimensional ℝ U']
  (j : U →ₗᵢ[ℝ] U')

open IndexingSet (mapIsometry)

/-- Addition twisted by `j`: the map `S^{U'-jB} ∧ S^{B-A} → S^{U'-jA}` with
`(c, a) ↦ j a + c`. -/
def isoAdd
    (A B : (IndexingSet.univ : IndexingSet U)) (hAB : A.1 ≤ B.1) :
    C(OnePoint ↥((mapIsometry j B).1ᗮ) ×
        OnePoint ↥(B.1 ⊓ A.1ᗮ),
      OnePoint ↥((mapIsometry j A).1ᗮ)) :=
  (sphereAdd (mapIsometry j A) (mapIsometry j B)
    (Submodule.map_mono hAB)).comp <|
      (ContinuousMap.id _).prodMap
        ⟨sphereHomeomorph j A B, (sphereHomeomorph j A B).continuous⟩

omit [FiniteDimensional ℝ U'] [FiniteDimensional ℝ U] in
/-- The homeomorphism `S^{B-A} ≅ S^{jB-jA}` given by `sphereHomeomorph j A B` has an inverse
taking `∞` to `∞`. -/
theorem sphereHomeomorph_symm_infty
    (A B : (IndexingSet.univ : IndexingSet U)) :
    (sphereHomeomorph j A B).symm ∞ = ∞ :=
  rfl

omit [FiniteDimensional ℝ U] in
/-- Any function taking a single value on the wedge factors through `isoAdd`. -/
theorem isoAdd_factors
    (A B : (IndexingSet.univ : IndexingSet U)) (hAB : A.1 ≤ B.1)
    {Q : Type}
    (D : OnePoint ↥((mapIsometry j B).1ᗮ) ×
      OnePoint ↥(B.1 ⊓ A.1ᗮ) → Q)
    (q : Q)
    (hD : ∀ z : OnePoint ↥((mapIsometry j B).1ᗮ) ×
      OnePoint ↥(B.1 ⊓ A.1ᗮ), (z.1 = ∞ ∨ z.2 = ∞) → D z = q) :
    Function.FactorsThrough D (isoAdd j A B hAB) := by
  have hfac := factorsThrough_smashExt
    (injective_addMap (mapIsometry j A) (mapIsometry j B) (Submodule.map_mono hAB))
    (fun z => D (z.1, (sphereHomeomorph j A B).symm z.2)) q (by
      rintro ⟨t, d⟩ (ht | hd)
      · exact hD _ (Or.inl ht)
      · obtain rfl : d = ∞ := hd
        exact hD _ (Or.inr (sphereHomeomorph_symm_infty j A B)))
  intro z z' hz
  have hdesc := hfac (a := (z.1, sphereHomeomorph j A B z.2))
    (b := (z'.1, sphereHomeomorph j A B z'.2)) hz
  simpa only [Homeomorph.symm_apply_apply] using hdesc

omit [FiniteDimensional ℝ U] in
/-- The map `isoAdd` is a topological quotient map. -/
theorem isQuotientMap_isoAdd
    (A B : (IndexingSet.univ : IndexingSet U)) (hAB : A.1 ≤ B.1) :
    IsQuotientMap (isoAdd j A B hAB) := by
  have honto : Function.Surjective (isoAdd j A B hAB) :=
    (surjective_sphereAdd _ _ _).comp
      (Function.surjective_id.prodMap (sphereHomeomorph j A B).surjective)
  have hc := (isoAdd j A B hAB).continuous
  exact hc.isClosedMap.isQuotientMap hc honto

/-- The family `E_j(S⁰)` attached to a linear isometry `j : U → U'` between finite-dimensional
spaces. Its value at `A` is `Σ^∞_{jA} S⁰`, the spectrum over `U'` whose top level is `S^{U'-jA}`;
the map `ρ_{A,B} : S^{U'-jB} ∧ S^{B-A} → S^{U'-jA}` is `(c, a) ↦ j a + c`. -/
def ofIsometrySZero :
    SpectrumFamily.OfIsometry.{0, 0, 0}
      j (∞ : Sphere 0) where
  spectrum A :=
    cofreeSpectrum U' (∞ : OnePoint ↥((mapIsometry j A).1ᗮ))
  rho A B hAB :=
    cofreeSmash (∞ : OnePoint ↥((mapIsometry j B).1ᗮ))
      (∞ : OnePoint ↥((mapIsometry j A).1ᗮ))
      (isoAdd j A B hAB) (fun _ => rfl) (fun t => sphereAdd_infty_right _ _ _ t)
  rho_universal A B hAB Y θ :=
    cofreeSmash_universal _ _ _ _ _ (isQuotientMap_isoAdd j A B hAB)
      (fun D q hD => isoAdd_factors j A B hAB D q hD) Y θ
  rho_self A _ r := by
    have step : ∀ t : OnePoint ↥((mapIsometry j A).1ᗮ),
        isoAdd j A A le_rfl (t, OnePoint.some 0) = t := by
      intro t
      induction t using OnePoint.rec with
      | infty => rfl
      | coe c =>
        refine congrArg OnePoint.some <| Subtype.ext ?_
        change j 0 + (c : U') = c
        rw [map_zero, zero_add]
    refine Subtype.ext <| ContinuousMap.ext fun s => ?_
    exact step (r.1 s)
  rho_trans A B C hAB hBC _ r a b := by
    have step : ∀ t : OnePoint ↥((mapIsometry j C).1ᗮ),
        isoAdd j A B hAB (isoAdd j B C hBC (t, OnePoint.some b), OnePoint.some a) =
          isoAdd j A C (hAB.trans hBC) (t, OnePoint.some ⟨a + b,
            add_mem (hBC a.2.1) b.2.1,
            add_mem a.2.2 (Submodule.orthogonal_le hAB b.2.2)⟩) := by
      intro t
      induction t using OnePoint.rec with
      | infty => rfl
      | coe c =>
        refine congrArg OnePoint.some <| Subtype.ext ?_
        change j (a : U) + (j (b : U) + (c : U')) = j ((a : U) + b) + c
        rw [map_add, add_assoc]
    refine Subtype.ext <| ContinuousMap.ext fun s => ?_
    exact step (r.1 s)
  unit A := sdUnit (mapIsometry j A)
  unit_universal A := sdUnit_universal (mapIsometry j A)
  rho_unit _ _ _ _ _ v a w d hw := by
    refine Subtype.ext <| ContinuousMap.ext fun s => ?_
    induction d using OnePoint.rec with
    | infty => exact rfl
    | coe _ =>
      induction s using OnePoint.rec with
      | infty => rfl
      | coe c =>
        refine congrArg OnePoint.some <| Subtype.ext ?_
        change j (a : U) + ((v : U') + c) = (w : U') + c
        rw [hw]
        abel

end Models

/-- The inclusion of the first axis, `t ↦ (t, 0)`, as a linear isometry `ℝ → ℝ²`. -/
def lineIsometry :
    ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearMap :=
    LinearMap.toSpanSingleton ℝ _ (EuclideanSpace.single 0 1)
  norm_map' r := by
    rw [LinearMap.toSpanSingleton_apply, norm_smul]
    rw [PiLp.norm_single, norm_one, mul_one]

/-- The family `E(S⁰)` in `S(ℝ; ℝ)`. At `0` it is `Σ^∞_0 S⁰`, with level `S¹` at `ℝ` and level
`ΩS¹` at `0`; at `ℝ` it is `Σ^∞_ℝ S⁰`, with levels `S⁰` and `ΩS⁰`. The isomorphism
`ρ_{0,ℝ} : Σ^∞_ℝ S⁰ ∧ S¹ ≅ Σ^∞_0 S⁰` comes from the addition `S⁰ ∧ S¹ → S¹`.
This is Example 2.1 of the source for `X = S⁰`: EKMM, Rings, modules, and algebras, p. 226.
Ours: taking `ℝ` as the universe where the source has `U`, and taking `X = S⁰`. -/
def lineSphereFamily :
    SpectrumFamily.OfSpace.{0, 0}
      (U := ℝ) (∞ : Sphere 0) :=
  ofSpaceSZero ℝ

/-- The family `E_f(S⁰)` in `S(ℝ²; ℝ)` where `f : ℝ → ℝ²` is `t ↦ (t, 0)`. Its value at `V` is
`Σ^∞_{fV} S⁰` over `ℝ²`, whose top level is `S^{ℝ²-fV}`: this is `S²` when `V = 0` and `S¹` when
`V = ℝ`.
This is Example 2.2 of the source for `X = S⁰`: EKMM, Rings, modules, and algebras, p. 226.
Ours: the choice of universes `ℝ` and `ℝ²`, of the isometry `f`, and of `X = S⁰`. -/
def lineIsoFamily :
    SpectrumFamily.OfIsometry.{0, 0, 0}
      lineIsometry (∞ : Sphere 0) :=
  ofIsometrySZero lineIsometry

/-- The family `E(S⁰)` regarded as an object of `S(ℝ; ℝ)`, so `U = U' = ℝ`: here
`E_0 = Σ^∞_0 S⁰` and `E_ℝ = Σ^∞_ℝ S⁰`, while `ρ_{0,ℝ} : Σ^∞_ℝ S⁰ ∧ S¹ ≅ Σ^∞_0 S⁰` is the addition
`S⁰ ∧ S¹ → S¹`.
It is an object of the category in §2 of the source (EKMM, Rings, modules, and algebras, p. 226),
whose objects assign a spectrum to every indexing space; it is ⸤EXAMPLE 2.1⸥ there, taken at
`X = S⁰`.
Ours: the choices `U = U' = ℝ` and `X = S⁰`. Witness: uncited. -/
def lineObj : SpectrumFamily.{0, 0, 0} ℝ ℝ := lineSphereFamily.toSpectrumFamily

/-- Negation `-1 : ℝ → ℝ` as a linear isometry. -/
def negIsometry : ℝ →ₗᵢ[ℝ] ℝ := (LinearIsometryEquiv.neg ℝ).toLinearIsometry

/-- Negation as a homeomorphism `Aᗮ ≅ (-A)ᗮ`, `c ↦ -c`. -/
def negOrth
    (A : (IndexingSet.univ : IndexingSet ℝ)) : ↥(A.1ᗮ) ≃ₜ
      ↥((IndexingSet.mapIsometry negIsometry A).1ᗮ) where
  toFun c := ⟨-(c : ℝ), (Submodule.mem_orthogonal _ _).2 (by
    rintro _ ⟨a, ha, rfl⟩
    change inner ℝ (-a) (-(c : ℝ)) = 0
    rw [inner_neg_neg]
    exact (Submodule.mem_orthogonal _ _).1 c.2 a ha)⟩
  invFun d := ⟨-(d : ℝ), (Submodule.mem_orthogonal _ _).2 (by
    intro a ha
    have hd := (Submodule.mem_orthogonal _ _).1 d.2 (negIsometry a) (Submodule.mem_map_of_mem ha)
    calc inner ℝ a (-(d : ℝ)) = -(inner ℝ a (d : ℝ)) := inner_neg_right _ _
      _ = inner ℝ (-a) (d : ℝ) := (inner_neg_left _ _).symm
      _ = 0 := hd)⟩
  left_inv c := Subtype.ext (neg_neg (c : ℝ))
  right_inv d := Subtype.ext (neg_neg (d : ℝ))
  continuous_toFun :=
    continuous_subtype_val.neg.subtype_mk _
  continuous_invFun :=
    continuous_subtype_val.neg.subtype_mk _

/-- Negation on spheres, `S^{ℝ-A} → S^{ℝ-(-A)}`, `c ↦ -c`. -/
def negSphere
    (A : (IndexingSet.univ : IndexingSet ℝ)) :
    C(OnePoint ↥(A.1ᗮ),
      OnePoint ↥((IndexingSet.mapIsometry negIsometry A).1ᗮ)) :=
  ⟨(negOrth A).onePointCongr,
    (negOrth A).onePointCongr.continuous⟩

/-- A based map `g : (S, s₀) → (R, r₀)` induces, by composing with `g` on the left, a map from
the prespectrum `Z ↦ map_*(S^{U-Z}, S)` to the prespectrum `Z ↦ map_*(S^{U-Z}, R)`. -/
def cofreePost
    {U : Type}
    [NormedAddCommGroup U]
    [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U]
    {S R : Type}
    [TopologicalSpace S] [TopologicalSpace R]
    {s₀ : S} {r₀ : R}
    (g : C(S, R)) (hg : g s₀ = r₀) :
    cofreePre U s₀ ⟶ cofreePre U r₀ where
  map _ := ⟨fun y => ⟨g.comp y.1, (congrArg g y.2).trans hg⟩,
    (g.continuous_postcomp.comp continuous_subtype_val).subtype_mk _⟩
  map_base _ :=
    Subtype.ext <| ContinuousMap.ext fun _ => hg
  map_structureMap _ _ _ _ := rfl

/-- The morphism `E(S⁰) → E_{-1}(S⁰)` of `S(ℝ; ℝ)` given on each sphere `S^{ℝ-V}` by `c ↦ -c`.
Compatibility with the `ρ`'s is the identity `-(a + c) = (-1)(a) + (-c)`. The target is the
case `f = -1` of Example 2.2, which extends Example 2.1
(EKMM, Rings, modules, and algebras, p. 226); no map of `S(U'; U)` is printed in the source, and
this one is ours.
Witness: uncited. -/
def lineNegHom : SpectrumFamily.Hom lineObj
    (ofIsometrySZero negIsometry).toSpectrumFamily where
  app A :=
    ObjectProperty.homMk <| cofreePost (negSphere A) rfl
  app_rho A B hAB _ z := by
    have step : ∀ (t : OnePoint ↥(B.1ᗮ)) (d : OnePoint ↥(B.1 ⊓ A.1ᗮ)),
        negSphere A (sphereAdd A B hAB (t, d)) =
          isoAdd negIsometry A B hAB (negSphere B t, d) := by
      intro t d
      induction t using OnePoint.rec with
      | infty => induction d using OnePoint.rec <;> rfl
      | coe c =>
        induction d using OnePoint.rec with
        | infty => rfl
        | coe b =>
          refine congrArg OnePoint.some <| Subtype.ext ?_
          change -((b : ℝ) + c) = -(b : ℝ) + -(c : ℝ)
          exact neg_add (b : ℝ) (c : ℝ)
    obtain ⟨r, d⟩ := z
    refine Subtype.ext <| ContinuousMap.ext fun s => ?_
    exact step (r.1 s) d

section Equiv

variable {U : Type}
  [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U]
  (e : U ≃ₗᵢ[ℝ] U)

/-- The restriction of `e` to a homeomorphism `Aᗮ ≅ (eA)ᗮ`, `c ↦ e c`. -/
def equivOrth
    (A : (IndexingSet.univ : IndexingSet U)) : ↥(A.1ᗮ) ≃ₜ
      ↥((IndexingSet.mapIsometry e.toLinearIsometry A).1ᗮ) where
  toFun c := ⟨e c, (Submodule.mem_orthogonal _ _).2 (by
    rintro _ ⟨a, ha, rfl⟩
    change inner ℝ (e a) (e c) = 0
    rw [e.inner_map_map]
    exact (Submodule.mem_orthogonal _ _).1 c.2 a ha)⟩
  invFun d := ⟨e.symm d, (Submodule.mem_orthogonal _ _).2 (by
    intro a ha
    rw [← e.inner_map_map, e.apply_symm_apply]
    exact (Submodule.mem_orthogonal _ _).1 d.2 (e a) (Submodule.mem_map_of_mem ha))⟩
  left_inv c := Subtype.ext (e.symm_apply_apply c)
  right_inv d := Subtype.ext (e.apply_symm_apply d)
  continuous_toFun :=
    (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- The homeomorphism of spheres `S^{U-A} ≅ S^{U-eA}` induced by `e`, `c ↦ e c`. -/
def equivSphere
    (A : (IndexingSet.univ : IndexingSet U)) : OnePoint ↥(A.1ᗮ) ≃ₜ
      OnePoint ↥((IndexingSet.mapIsometry e.toLinearIsometry A).1ᗮ) :=
  (equivOrth e A).onePointCongr

/-- The morphism `E(S⁰) → E_e(S⁰)` of `S(U; U)` given on each sphere `S^{U-V}` by `c ↦ e c`.
Compatibility with the `ρ`'s is the additivity `e(a + c) = e a + e c`. -/
def equivHom :
    SpectrumFamily.Hom
      (ofSpaceSZero U).toSpectrumFamily
      (ofIsometrySZero e.toLinearIsometry).toSpectrumFamily where
  app A := ObjectProperty.homMk <|
    cofreePost ⟨equivSphere e A, (equivSphere e A).continuous⟩ rfl
  app_rho A B hAB _ z := by
    have step : ∀ (t : OnePoint ↥(B.1ᗮ)) (d : OnePoint ↥(B.1 ⊓ A.1ᗮ)),
        equivSphere e A (sphereAdd A B hAB (t, d)) =
          isoAdd e.toLinearIsometry A B hAB (equivSphere e B t, d) := by
      intro t d
      induction t using OnePoint.rec with
      | infty => induction d using OnePoint.rec <;> rfl
      | coe c =>
        induction d using OnePoint.rec with
        | infty => rfl
        | coe b =>
          refine congrArg OnePoint.some <| Subtype.ext ?_
          change e ((b : U) + c) = e b + e c
          exact map_add e (b : U) (c : U)
    obtain ⟨r, d⟩ := z
    refine Subtype.ext <| ContinuousMap.ext fun s => ?_
    exact step (r.1 s) d

/-- The morphism `E_e(S⁰) → E(S⁰)` of `S(U; U)` in the other direction, given on each sphere by
`c ↦ e⁻¹ c`. -/
def equivInvHom :
    SpectrumFamily.Hom
      (ofIsometrySZero e.toLinearIsometry).toSpectrumFamily
      (ofSpaceSZero U).toSpectrumFamily where
  app A := ObjectProperty.homMk <|
    cofreePost ⟨(equivSphere e A).symm, (equivSphere e A).symm.continuous⟩ rfl
  app_rho A B hAB _ z := by
    have step : ∀ (t : OnePoint ↥((IndexingSet.mapIsometry e.toLinearIsometry B).1ᗮ))
        (d : OnePoint ↥(B.1 ⊓ A.1ᗮ)),
        (equivSphere e A).symm (isoAdd e.toLinearIsometry A B hAB (t, d)) =
          sphereAdd A B hAB ((equivSphere e B).symm t, d) := by
      intro t d
      induction t using OnePoint.rec with
      | infty => induction d using OnePoint.rec <;> rfl
      | coe c =>
        induction d using OnePoint.rec with
        | infty => rfl
        | coe b =>
          refine congrArg OnePoint.some <| Subtype.ext ?_
          change e.symm (e (b : U) + c) = b + e.symm c
          rw [map_add, e.symm_apply_apply]
    obtain ⟨r, d⟩ := z
    refine Subtype.ext <| ContinuousMap.ext fun s => ?_
    exact step (r.1 s) d

/-- The isomorphism `E(S⁰) ≅ E_e(S⁰)` of `S(U; U)` given on each sphere by `c ↦ e c`. -/
def equivIso :
    (ofSpaceSZero U).toSpectrumFamily ≅
      (ofIsometrySZero
        e.toLinearIsometry).toSpectrumFamily where
  hom := equivHom e
  inv := equivInvHom e
  hom_inv_id := by
    refine SpectrumFamily.Hom.ext <| funext fun A => ObjectProperty.hom_ext _ <|
      Prespectrum.Hom.ext <| funext fun _ => ContinuousMap.ext fun m =>
        Subtype.ext <| ContinuousMap.ext fun t => ?_
    exact (equivSphere e A).symm_apply_apply (m.1 t)
  inv_hom_id := by
    refine SpectrumFamily.Hom.ext <| funext fun A => ObjectProperty.hom_ext _ <|
      Prespectrum.Hom.ext <| funext fun _ => ContinuousMap.ext fun m =>
        Subtype.ext <| ContinuousMap.ext fun t => ?_
    exact (equivSphere e A).apply_symm_apply (m.1 t)

end Equiv

section Competitors

variable {U : Type}
  [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U]

omit [FiniteDimensional ℝ U] in
/-- If `-w = w` in a real inner product space, then `w = 0`. -/
theorem eq_zero_of_neg_eq
    {w : U} (hw : -w = w) : w = 0 := by
  have twice : (2 : ℝ) • w = 0 := by
    rw [two_smul]
    calc w + w = -w + w := congrArg (fun y => y + w) hw.symm
      _ = 0 := neg_add_cancel w
  exact (smul_eq_zero.mp twice).resolve_left two_ne_zero

/-- The antipode `c ↦ -c` of the sphere `S^{U-A}`, fixing `∞`. -/
def negS
    (A : (IndexingSet.univ : IndexingSet U)) :
    C(OnePoint ↥(A.1ᗮ),
      OnePoint ↥(A.1ᗮ)) :=
  ⟨(Homeomorph.neg ↥(A.1ᗮ)).onePointCongr,
    (Homeomorph.neg ↥(A.1ᗮ)).onePointCongr.continuous⟩

/-- For `v ∈ Aᗮ`, the based map `0 ↦ v` as a point of `map_*(S^{U-U}, S^{U-A})`, the top level of
`Σ^∞_A S⁰`. -/
def topPt
    (A : (IndexingSet.univ : IndexingSet U)) (v : ↥(A.1ᗮ)) :
    (cofreePre U
      (∞ : OnePoint ↥(A.1ᗮ))).space topIdx :=
  topEmb U
    (∞ : OnePoint ↥(A.1ᗮ)) (OnePoint.some v)

/-- The pairing `Σ^∞_W S⁰ ∧ S^{W-V} → Σ^∞_V S⁰` that is constant at the basepoint on every
level. -/
def zeroRho
    {W' V' : (IndexingSet.univ : IndexingSet U)}
    {T : Type} [TopologicalSpace T] :
    SpacePairingHom
      (cofreePre U
        (∞ : OnePoint ↥(W'.1ᗮ)))
      (∞ : OnePoint T)
      (cofreePre U
        (∞ : OnePoint ↥(V'.1ᗮ))) :=
  ⟨fun L => ContinuousMap.const _ ((cofreePre U _).base L),
    fun _ _ => rfl,
    fun _ _ => rfl,
    fun L M hLM z _ => ((cofreePre U _).structureMap_base L M hLM z.2).symm⟩

/-- The unit of `Σ^∞_A S⁰` replaced by the map constant at the basepoint on every level. -/
def zeroUnit
    (A : (IndexingSet.univ : IndexingSet U)) :
    ShiftDesuspensionHom A (∞ : Sphere 0)
      (cofreePre U (∞ : OnePoint ↥(A.1ᗮ))) :=
  ⟨fun L _ => ContinuousMap.const _ ((cofreePre U _).base L),
    fun _ _ _ => rfl,
    fun _ _ _ => rfl,
    fun L M _ hLM _ t _ =>
      ((cofreePre U _).structureMap_base L M hLM (OnePoint.some t)).symm⟩

/-- On `Σ^∞_A S⁰` the identity differs from the zero map, whatever `A` is. The point `0 ↦ v` of
the top level is not the basepoint for any `v ∈ Aᗮ`; `v = 0` is allowed, so `A = U` is covered. -/
theorem id_ne_zero
    (A : (IndexingSet.univ : IndexingSet U)) (v : ↥(A.1ᗮ)) :
    𝟙 (cofreeSpectrum U (∞ : OnePoint ↥(A.1ᗮ))) ≠
      ObjectProperty.homMk (Prespectrum.constHom _ _) := by
  intro hid
  refine OnePoint.coe_ne_infty v ?_
  exact congrArg
    (fun φ : cofreeSpectrum U (∞ : OnePoint ↥(A.1ᗮ)) ⟶
        cofreeSpectrum U (∞ : OnePoint ↥(A.1ᗮ)) =>
      ((φ.hom.map topIdx (topPt A v) :
        (cofreePre U (∞ : OnePoint ↥(A.1ᗮ))).space topIdx).1 (OnePoint.some 0))) hid

/-- Competitor for `rho_universal`: the zero map in the place of `ρ_{A,B}` does not present `E_A`
as `E_B ∧ S^{B-A}`, for any `A` and `B`, because the maps `1` and `0` of `E_A` have the same
restriction `0` along it. -/
theorem not_rho_universal_zeroRho
    (A B : (IndexingSet.univ : IndexingSet U)) (v : ↥(A.1ᗮ))
    {T : Type} [TopologicalSpace T] :
    ¬ ∀ (E : Spectrum.{0, 0} (IndexingSet.univ (U := U)))
      (θ : SpacePairingHom
        (cofreePre U (∞ : OnePoint ↥(B.1ᗮ))) (∞ : OnePoint T) E.obj),
      ∃! φ : cofreeSpectrum U (∞ : OnePoint ↥(A.1ᗮ)) ⟶ E,
        ∀ L, (φ.hom.map L).comp ((zeroRho (W' := B) (V' := A)).map L) = θ.map L := by
  intro huniv
  refine id_ne_zero A v ((huniv _ zeroRho).unique ?_ ?_)
  · exact fun _ => ContinuousMap.ext fun _ => rfl
  · exact fun _ => ContinuousMap.ext fun _ => rfl

/-- Competitor for `unit_universal`: the zero unit in the place of `η_A` does not present `E_A` as
`Σ^∞_A S⁰`, for any `A`, because the maps `1` and `0` of `E_A` have the same restriction `0`
along it. -/
theorem not_unit_universal_zeroUnit
    (A : (IndexingSet.univ : IndexingSet U)) (v : ↥(A.1ᗮ)) :
    ¬ ∀ (E : Spectrum.{0, 0} (IndexingSet.univ (U := U)))
      (θ : ShiftDesuspensionHom A (∞ : Sphere 0) E.obj),
      ∃! ψ : cofreeSpectrum U (∞ : OnePoint ↥(A.1ᗮ)) ⟶ E,
        ∀ L hL, (ψ.hom.map L).comp ((zeroUnit A).map L hL) = θ.map L hL := by
  intro huniv
  refine id_ne_zero A v ((huniv _ (zeroUnit A)).unique ?_ ?_)
  · exact fun _ _ => ContinuousMap.ext fun _ => rfl
  · exact fun _ _ => ContinuousMap.ext fun _ => rfl

/-- The pairing `Σ^∞_B S⁰ ∧ S^{B-A} → Σ^∞_A S⁰` with the wrong sign, `(g, a) ↦ -(a + g(-))`. -/
def negRho
    (A B : (IndexingSet.univ : IndexingSet U)) (hAB : A.1 ≤ B.1) :
    SpacePairingHom
      (cofreePre U (∞ : OnePoint ↥(B.1ᗮ)))
      (∞ : OnePoint ↥(B.1 ⊓ A.1ᗮ))
      (cofreePre U (∞ : OnePoint ↥(A.1ᗮ))) :=
  cofreeSmash _ _ ((negS A).comp (sphereAdd A B hAB)) (fun _ => rfl) fun t => by
    change negS A (sphereAdd A B hAB (t, ∞)) = ∞
    rw [sphereAdd_infty_right]
    rfl

/-- Competitor for `rho_self`: the pairing `ρ_{A,B}(g, a) = -(a + g)` fails
`ρ_{A,A}(r, 0) = r`. -/
theorem not_rho_self_negRho
    (A : (IndexingSet.univ : IndexingSet U)) (v : ↥(A.1ᗮ)) (hv : v ≠ 0) :
    ¬ ∀ (L : IndexingSet.univ (U := U)) r,
      (negRho A A le_rfl).map L (r, OnePoint.some 0) = r := by
  intro hall
  have heval := congrArg
    (fun m : (cofreePre U (∞ : OnePoint ↥(A.1ᗮ))).space topIdx => m.1 (OnePoint.some 0))
    (hall topIdx (topPt A v))
  have hneg : -((0 : U) + v) = v := congrArg Subtype.val (OnePoint.coe_injective heval)
  simp only [zero_add] at hneg
  exact hv <| Subtype.ext <| eq_zero_of_neg_eq hneg

/-- Competitor for `rho_trans`: for the pairing `ρ_{A,B}(g, a) = -(a + g)`, applying `ρ_{A,A}(-, 0)`
twice gives back `r`, while `ρ_{A,A}(r, 0 + 0)` is `-r`, and `r ≠ -r`. -/
theorem not_rho_trans_negRho
    (A : (IndexingSet.univ : IndexingSet U)) (v : ↥(A.1ᗮ)) (hv : v ≠ 0) :
    ¬ ∀ (L : IndexingSet.univ (U := U)) r (s t : ↥(A.1 ⊓ A.1ᗮ)),
      (negRho A A le_rfl).map L
          ((negRho A A le_rfl).map L (r, OnePoint.some t), OnePoint.some s) =
        (negRho A A le_rfl).map L
          (r, OnePoint.some ⟨s + t, add_mem s.2.1 t.2.1, add_mem s.2.2 t.2.2⟩) := by
  intro hall
  have heval := congrArg
    (fun m : (cofreePre U (∞ : OnePoint ↥(A.1ᗮ))).space topIdx => m.1 (OnePoint.some 0))
    (hall topIdx (topPt A v) 0 0)
  have hneg : -((0 : U) + -((0 : U) + v)) = -(((0 : U) + 0) + v) :=
    congrArg Subtype.val (OnePoint.coe_injective heval)
  simp only [zero_add, neg_neg] at hneg
  exact hv <| Subtype.ext <| eq_zero_of_neg_eq hneg.symm

/-- Competitor for `rho_unit` of `E(S⁰)`: the pairing `ρ_{A,B}(g, a) = -(a + g)` fails
`ρ_{A,A}(η_A(0, y), 0) = η_A(0, y)`. -/
theorem not_rho_unit_negRho
    (A : (IndexingSet.univ : IndexingSet U)) (v : ↥(A.1ᗮ)) (hv : v ≠ 0) :
    ¬ ∀ (b s t : ↥(A.1 ⊓ A.1ᗮ)) (y : Sphere 0), (t : U) = b + s →
      (negRho A A le_rfl).map A
          ((sdUnit A).map A le_rfl (OnePoint.some b, y), OnePoint.some s) =
        (sdUnit A).map A le_rfl (OnePoint.some t, y) := by
  intro hall
  have heval := congrArg
    (fun m : (cofreePre U (∞ : OnePoint ↥(A.1ᗮ))).space A => m.1 (OnePoint.some v))
    (hall 0 0 0 sZeroOne (add_zero 0).symm)
  have hneg : -((0 : U) + ((0 : U) + v)) = (0 : U) + v :=
    congrArg Subtype.val (OnePoint.coe_injective heval)
  simp only [zero_add] at hneg
  exact hv <| Subtype.ext <| eq_zero_of_neg_eq hneg

end Competitors

section CompetitorsIso

variable {U : Type}
  [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U]
  {U' : Type}
  [NormedAddCommGroup U']
  [InnerProductSpace ℝ U']
  [FiniteDimensional ℝ U']
  (j : U →ₗᵢ[ℝ] U')

open IndexingSet (mapIsometry)

/-- The pairing `Σ^∞_{jB} S⁰ ∧ S^{B-A} → Σ^∞_{jA} S⁰` with the wrong sign,
`(g, a) ↦ -(j a + g(-))`. -/
def negIsoRho
    (A B : (IndexingSet.univ : IndexingSet U)) (hAB : A.1 ≤ B.1) :
    SpacePairingHom
      (cofreePre U' (∞ : OnePoint ↥((mapIsometry j B).1ᗮ)))
      (∞ : OnePoint ↥(B.1 ⊓ A.1ᗮ))
      (cofreePre U' (∞ : OnePoint ↥((mapIsometry j A).1ᗮ))) :=
  cofreeSmash _ _ ((negS (mapIsometry j A)).comp (isoAdd j A B hAB)) (fun _ => rfl) fun t => by
    change negS (mapIsometry j A) (sphereAdd _ _ _ (t, ∞)) = ∞
    rw [sphereAdd_infty_right]
    rfl

omit [FiniteDimensional ℝ U] in
/-- Competitor for `rho_self` of `E_j(S⁰)`: the pairing `ρ_{A,B}(g, a) = -(j a + g)` fails
`ρ_{A,A}(r, 0) = r`. -/
theorem not_rho_self_negIsoRho
    (A : (IndexingSet.univ : IndexingSet U))
    (v : ↥((mapIsometry j A).1ᗮ)) (hv : v ≠ 0) :
    ¬ ∀ (L : IndexingSet.univ (U := U')) r,
      (negIsoRho j A A le_rfl).map L (r, OnePoint.some 0) = r := by
  intro hall
  have heval := congrArg
    (fun m : (cofreePre U' (∞ : OnePoint ↥((mapIsometry j A).1ᗮ))).space topIdx =>
      m.1 (OnePoint.some 0))
    (hall topIdx (topPt (mapIsometry j A) v))
  have hneg : -(j (0 : U) + (v : U')) = v :=
    congrArg Subtype.val (OnePoint.coe_injective heval)
  simp only [map_zero, zero_add] at hneg
  exact hv <| Subtype.ext <| eq_zero_of_neg_eq hneg

omit [FiniteDimensional ℝ U] in
/-- Competitor for `rho_trans` of `E_j(S⁰)`: for the pairing `ρ_{A,B}(g, a) = -(j a + g)`, applying
`ρ_{A,A}(-, 0)` twice gives back `r`, while `ρ_{A,A}(r, 0 + 0)` is `-r`, and `r ≠ -r`. -/
theorem not_rho_trans_negIsoRho
    (A : (IndexingSet.univ : IndexingSet U))
    (v : ↥((mapIsometry j A).1ᗮ)) (hv : v ≠ 0) :
    ¬ ∀ (L : IndexingSet.univ (U := U')) r (s t : ↥(A.1 ⊓ A.1ᗮ)),
      (negIsoRho j A A le_rfl).map L
          ((negIsoRho j A A le_rfl).map L (r, OnePoint.some t), OnePoint.some s) =
        (negIsoRho j A A le_rfl).map L
          (r, OnePoint.some ⟨s + t, add_mem s.2.1 t.2.1, add_mem s.2.2 t.2.2⟩) := by
  intro hall
  have heval := congrArg
    (fun m : (cofreePre U' (∞ : OnePoint ↥((mapIsometry j A).1ᗮ))).space topIdx =>
      m.1 (OnePoint.some 0))
    (hall topIdx (topPt (mapIsometry j A) v) 0 0)
  have hneg : -(j (0 : U) + -(j (0 : U) + (v : U'))) = -(j ((0 : U) + 0) + v) :=
    congrArg Subtype.val (OnePoint.coe_injective heval)
  simp only [add_zero, map_zero, zero_add, neg_neg] at hneg
  exact hv <| Subtype.ext <| eq_zero_of_neg_eq hneg.symm

omit [FiniteDimensional ℝ U] in
/-- Competitor for `rho_unit` of `E_j(S⁰)`: the pairing `ρ_{A,B}(g, a) = -(j a + g)` fails
`ρ_{A,A}(η_A(0, y), 0) = η_A(0, y)`. -/
theorem not_rho_unit_negIsoRho
    (A : (IndexingSet.univ : IndexingSet U))
    (v : ↥((mapIsometry j A).1ᗮ)) (hv : v ≠ 0) :
    ¬ ∀ (b : ↥((mapIsometry j A).1 ⊓ (mapIsometry j A).1ᗮ))
      (s : ↥(A.1 ⊓ A.1ᗮ))
      (t : ↥((mapIsometry j A).1 ⊓ (mapIsometry j A).1ᗮ))
      (y : Sphere 0), (t : U') = b + j s →
      (negIsoRho j A A le_rfl).map (mapIsometry j A)
          ((sdUnit (mapIsometry j A)).map (mapIsometry j A) le_rfl (OnePoint.some b, y),
            OnePoint.some s) =
        (sdUnit (mapIsometry j A)).map (mapIsometry j A) le_rfl (OnePoint.some t, y) := by
  intro hall
  have heval := congrArg
    (fun m : (cofreePre U' (∞ : OnePoint ↥((mapIsometry j A).1ᗮ))).space (mapIsometry j A) =>
      m.1 (OnePoint.some v))
    (hall 0 0 0 sZeroOne (by simp only [ZeroMemClass.coe_zero, map_zero, add_zero]))
  have hneg : -(j (0 : U) + ((0 : U') + v)) = (0 : U') + v :=
    congrArg Subtype.val (OnePoint.coe_injective heval)
  simp only [map_zero, zero_add] at hneg
  exact hv <| Subtype.ext <| eq_zero_of_neg_eq hneg

end CompetitorsIso

section CompetitorHom

variable {U : Type}
  [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U]
  (k : U ≃ₗᵢ[ℝ] U)

/-- For each `A`, the map of spectra `E(S⁰)_A → E_k(S⁰)_A` induced by `c ↦ -k c` on `S^{U-A}`. -/
def negEquivApp
    (A : (IndexingSet.univ : IndexingSet U)) :
    (ofSpaceSZero U).spectrum A ⟶
      (ofIsometrySZero k.toLinearIsometry).spectrum A :=
  ObjectProperty.homMk
    (cofreePost
      ((negS _).comp ⟨equivSphere k A, (equivSphere k A).continuous⟩) rfl)

/-- Competitor for `app_rho`: the family `c ↦ -k c` is not compatible with the `ρ`'s of `E(S⁰)` and
`E_k(S⁰)`, since a nonzero `w` in `B - A` has `-k(w + 0) ≠ k w + (-k 0)`. -/
theorem not_app_rho_negEquivApp
    (A B : (IndexingSet.univ : IndexingSet U)) (hAB : A.1 ≤ B.1)
    (w : ↥(B.1 ⊓ A.1ᗮ)) (hw : w ≠ 0) :
    ¬ ∀ (L : IndexingSet.univ (U := U)) z,
      (negEquivApp k A).hom.map L (((ofSpaceSZero U).rho A B hAB).map L z) =
        ((ofIsometrySZero k.toLinearIsometry).rho A B hAB).map L
          ((negEquivApp k B).hom.map L z.1, z.2) := by
  intro hall
  have heval := congrArg
    (fun m : (cofreePre U
        (∞ : OnePoint ↥((IndexingSet.mapIsometry k.toLinearIsometry A).1ᗮ))).space topIdx =>
      m.1 (OnePoint.some 0))
    (hall topIdx (topPt B 0, OnePoint.some w))
  have hneg : -(k ((w : U) + 0)) = k w + -(k (0 : U)) :=
    congrArg Subtype.val (OnePoint.coe_injective heval)
  simp only [add_zero, map_zero, neg_zero] at hneg
  have hkw : k (w : U) = 0 := eq_zero_of_neg_eq hneg
  have hw0 : (w : U) = 0 := k.injective (hkw.trans (map_zero k).symm)
  exact hw <| Subtype.ext hw0

end CompetitorHom

/-- `ℝ²` with its Euclidean inner product, which serves as the universe of the models below. -/
abbrev Plane : Type :=
  EuclideanSpace ℝ (Fin 2)

/-- The index `0`: the zero subspace among the finite-dimensional subspaces of `U`. -/
def botIdx
    {U : Type}
    [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] : (IndexingSet.univ : IndexingSet U) :=
  ⟨⊥,
    show FiniteDimensional ℝ (⊥ : Submodule ℝ U) from
      inferInstance⟩

/-- The inclusion of `ℝ²` in `ℝ³` as the first two coordinates, `(x, y) ↦ (x, y, 0)`, a linear
isometry. -/
def planeIsometry :
    Plane →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearMap :=
    (LinearMap.toSpanSingleton ℝ _
        (EuclideanSpace.single 0 1)).comp
      (EuclideanSpace.proj (0 : Fin 2) :
        Plane →L[ℝ] ℝ).toLinearMap +
    (LinearMap.toSpanSingleton ℝ _
        (EuclideanSpace.single 1 1)).comp
      (EuclideanSpace.proj (1 : Fin 2) :
        Plane →L[ℝ] ℝ).toLinearMap
  norm_map' w := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq,
      LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_coe, EuclideanSpace.coe_proj,
      LinearMap.toSpanSingleton_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ↓reduceIte,
      zero_ne_one, one_ne_zero, add_zero, zero_add, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

/-- The first standard basis vector `e₀` of `ℝⁿ⁺¹`, regarded as an element of the orthogonal
complement of the zero subspace. -/
def unitBotOrth (m : ℕ) :
    ↥((botIdx :
      (IndexingSet.univ : IndexingSet (EuclideanSpace ℝ (Fin (m + 1))))).1ᗮ) :=
  ⟨EuclideanSpace.single 0 1, by
    show _ ∈
      (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))))ᗮ
    rw [Submodule.bot_orthogonal_eq_top]
    exact Submodule.mem_top⟩

/-- The vector `e₀` is nonzero, since its norm is `1`. -/
theorem unitBotOrth_ne_zero (m : ℕ) :
    unitBotOrth m ≠ 0 := by
  intro hzero
  have hcoe := congrArg Subtype.val hzero
  have hsingle :
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (m + 1))) = 0 := hcoe
  have hone : (1 : ℝ) = 0 :=
    calc
      (1 : ℝ) = ‖(1 : ℝ)‖ := norm_one.symm
      _ = ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (m + 1)))‖ :=
        (PiLp.norm_single 2 (fun _ => ℝ) (0 : Fin (m + 1)) (1 : ℝ)).symm
      _ = 0 := by rw [hsingle, norm_zero]
  exact one_ne_zero hone

/-- With `f = planeIsometry`, the basis vector `e₀` of `ℝ³` as an element of `(f 0)ᗮ`. -/
def unitMapBotOrth :
    ↥((IndexingSet.mapIsometry planeIsometry
      (botIdx : (IndexingSet.univ : IndexingSet Plane))).1ᗮ) :=
  ⟨EuclideanSpace.single 0 1, by
    show _ ∈
      ((⊥ : Submodule ℝ Plane).map
        planeIsometry.toLinearMap)ᗮ
    rw [Submodule.map_bot, Submodule.bot_orthogonal_eq_top]
    exact Submodule.mem_top⟩

/-- The vector `e₀` of `ℝ³` is nonzero. -/
theorem unitMapBotOrth_ne_zero :
    unitMapBotOrth ≠ 0 := by
  intro hzero
  have hcoe := congrArg Subtype.val hzero
  refine unitBotOrth_ne_zero 2 <| Subtype.ext ?_
  exact hcoe

/-- The basis vector `e₀` of the plane, as an element of `ℝ² ⊓ 0ᗮ`. -/
def unitTopBot :
    ↥((topIdx : (IndexingSet.univ : IndexingSet Plane)).1 ⊓
      (botIdx : (IndexingSet.univ : IndexingSet Plane)).1ᗮ) :=
  ⟨EuclideanSpace.single 0 1,
    Submodule.mem_top,
    (unitBotOrth 1).2⟩

/-- The vector `e₀` of `ℝ²` is nonzero. -/
theorem unitTopBot_ne_zero :
    unitTopBot ≠ 0 := by
  intro hzero
  have hcoe := congrArg Subtype.val hzero
  refine unitBotOrth_ne_zero 1 <| Subtype.ext ?_
  exact hcoe

/-- The family `E(S⁰)` for the universe `U = ℝ²`: Example 2.1 of the source at `X = S⁰` (EKMM,
Rings, modules, and algebras, p. 226). Its member at `V` is `E(S⁰)_V = Σ^∞_V S⁰`, the spectrum
`Z ↦ map_*(S^{ℝ²-Z}, S^{ℝ²-V})`, whose top level is `S^{ℝ²-V}`: this is `S²` for `V = 0`, `S¹`
for a line and `S⁰` for `V = ℝ²`. The map `ρ_{V,W}` is given by addition
`S^{ℝ²-W} ∧ S^{W-V} → S^{ℝ²-V}`. Ours: taking `X = S⁰`, and the finite-dimensional universe `ℝ²`
where the source has `U`. -/
def planeSphereFamily :
    SpectrumFamily.OfSpace.{0, 0}
      (U := Plane) (∞ : Sphere 0) :=
  ofSpaceSZero Plane

/-- The object `E(S⁰)` of `S(ℝ²; ℝ²)`, which is an instance of the category in §2 of the source:
EKMM, Rings, modules, and algebras, p. 226, where an object assigns a spectrum to every indexing
space, and the isomorphisms are required to be transitive, i.e. compatible with composition.
The first example of an object given there is ⸤EXAMPLE 2.1⸥. Ours: the choices
`U = U' = ℝ²` and `X = S⁰`. Witness: uncited. -/
def planeObj :
    SpectrumFamily.{0, 0, 0} Plane Plane :=
  planeSphereFamily.toSpectrumFamily

/-- The family `E_f(S⁰)` in `S(ℝ³; ℝ²)`, where `f : ℝ² → ℝ³` is `(x, y) ↦ (x, y, 0)`: Example 2.2
of the source at `X = S⁰` (EKMM, Rings, modules, and algebras, p. 226). That example extends
Example 2.1 by attaching a spectrum `E_f(X)` to a linear isometry `f`. In the present case
`E_f(S⁰)_V = Σ^∞_{fV} S⁰` is a spectrum over `ℝ³` whose top level is `S^{ℝ³-fV}`, and
`ρ_{V,W}(c, a) = f a + c`. Ours: the isometry `f`, its universes `ℝ²` and `ℝ³`, and `X = S⁰`. -/
def planeIsoFamily :
    SpectrumFamily.OfIsometry.{0, 0, 0}
      planeIsometry (∞ : Sphere 0) :=
  ofIsometrySZero planeIsometry

/-- The morphism `E(S⁰) → E_{-1}(S⁰)` of `S(ℝ²; ℝ²)` given on each sphere `S^{ℝ²-V}` by negation
`c ↦ -c`. The target is Example 2.2 of the source at `f = -1` (EKMM, Rings, modules, and
algebras, p. 226). The source does not write out any morphism of `S(U'; U)`, so this one is ours.
Witness: uncited. -/
def planeNegHom :
    SpectrumFamily.Hom
      planeObj
      (ofIsometrySZero
        (LinearIsometryEquiv.neg ℝ :
          Plane ≃ₗᵢ[ℝ] Plane).toLinearIsometry).toSpectrumFamily :=
  equivHom <| LinearIsometryEquiv.neg ℝ

/-- For the identity isometry of `ℝ²`, the construction behind `planeIsoFamily` yields
`E_{id}(S⁰)`, and this is isomorphic to `E(S⁰)` in `S(ℝ²; ℝ²)`. Ours: the statement
`E_{id}(X) ≅ E(X)` is not made in EKMM, Rings, modules, and algebras, p. 226, Example 2.2;
this is our understanding of how that example extends Example 2.1. The isometry used is
`id` and not `planeIsometry`; `planeIsoFamily_rho_topPt` is a first theorem about
`planeIsoFamily` itself. -/
theorem planeObj_iso_ofIsometry_id :
    Nonempty
      (planeObj ≅
        (ofIsometrySZero
          (LinearIsometryEquiv.refl ℝ Plane).toLinearIsometry).toSpectrumFamily) :=
  ⟨equivIso (LinearIsometryEquiv.refl ℝ Plane)⟩

/-- The morphism `planeNegHom` is invertible in `S(ℝ²; ℝ²)`. (Only the existence of an inverse is
asserted; the one used in the proof is `equivInvHom`, which is `c ↦ -c` on every sphere.) -/
theorem planeNegHom_isIso :
    IsIso (C := SpectrumFamily.{0, 0, 0} Plane Plane)
      planeNegHom := by
  have hiso :=
    Iso.isIso_hom (equivIso (LinearIsometryEquiv.neg ℝ : Plane ≃ₗᵢ[ℝ] Plane))
  exact hiso

/-- Value row: `E(S⁰)_0` over `ℝ²` has more than one point in its top level. -/
theorem planeObj_not_subsingleton : ¬ Subsingleton
    ((planeObj.spectrum botIdx).obj.space topIdx) := by
  intro hone
  have heval := congrArg
    (fun m : (cofreePre Plane
        (∞ : OnePoint
          ↥((botIdx : (IndexingSet.univ : IndexingSet Plane)).1ᗮ))).space topIdx =>
      m.1 (OnePoint.some 0))
    (hone.elim (topPt botIdx (unitBotOrth 1)) ((cofreePre Plane _).base topIdx))
  exact OnePoint.coe_ne_infty (unitBotOrth 1) heval

/-- Value row: `planeNegHom` takes the point `0 ↦ e₀` in the top level of `E(S⁰)_0` to the point
`0 ↦ -e₀`. -/
theorem planeNegHom_app_topPt :
    ((planeNegHom.app botIdx).hom.map topIdx
        (topPt botIdx (unitBotOrth 1))).1
        (OnePoint.some 0) =
      OnePoint.some
        ⟨-EuclideanSpace.single 0 1, by
          show _ ∈
            ((⊥ : Submodule ℝ Plane).map
              (LinearIsometryEquiv.neg ℝ :
                Plane ≃ₗᵢ[ℝ] Plane).toLinearIsometry.toLinearMap)ᗮ
          rw [Submodule.map_bot, Submodule.bot_orthogonal_eq_top]
          exact Submodule.mem_top⟩ :=
  rfl

/-- The clause `rho_universal` for `planeObj` is false once the zero map takes the place of
`ρ_{A,B}`. -/
theorem planeObj_not_rho_universal_zeroRho :
    ¬ ∀ A B : (IndexingSet.univ : IndexingSet Plane), A.1 ≤ B.1 →
      ∀ (K : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet Plane))
        (φ : SpacePairingHom (planeObj.spectrum B).obj
          (∞ : OnePoint ↥(B.1 ⊓ A.1ᗮ)) K.obj),
        ∃! ψ : planeObj.spectrum A ⟶ K,
          ∀ L, (ψ.hom.map L).comp ((zeroRho (W' := B) (V' := A)).map L) = φ.map L :=
  fun hall =>
    not_rho_universal_zeroRho botIdx botIdx (unitBotOrth 1)
      (hall botIdx botIdx le_rfl)

/-- The clause `rho_self` for `planeObj` is false for `ρ_{A,B}(g, a) = -(a + g)`. -/
theorem planeObj_not_rho_self_negRho :
    ¬ ∀ (A L : (IndexingSet.univ : IndexingSet Plane)) r,
      (negRho A A le_rfl).map L (r, OnePoint.some 0) = r :=
  fun hall =>
    not_rho_self_negRho botIdx (unitBotOrth 1) (unitBotOrth_ne_zero 1)
      (hall botIdx)

/-- The clause `rho_trans` for `planeObj` is false for `ρ_{A,B}(g, a) = -(a + g)`. -/
theorem planeObj_not_rho_trans_negRho :
    ¬ ∀ (A B C : (IndexingSet.univ : IndexingSet Plane))
      (hAB : A.1 ≤ B.1) (hBC : B.1 ≤ C.1)
      (L : (IndexingSet.univ : IndexingSet Plane)) r
      (s : ↥(B.1 ⊓ A.1ᗮ)) (t : ↥(C.1 ⊓ B.1ᗮ)),
      (negRho A B hAB).map L
          ((negRho B C hBC).map L (r, OnePoint.some t), OnePoint.some s) =
        (negRho A C (hAB.trans hBC)).map L
          (r, OnePoint.some ⟨s + t,
            add_mem (hBC s.2.1) t.2.1,
            add_mem s.2.2 (Submodule.orthogonal_le hAB t.2.2)⟩) :=
  fun hall =>
    not_rho_trans_negRho botIdx (unitBotOrth 1) (unitBotOrth_ne_zero 1)
      (hall botIdx botIdx botIdx le_rfl le_rfl)

/-- The clause `unit_universal` for `planeSphereFamily` is false once the zero unit takes the
place of `η_A`. -/
theorem planeSphereFamily_not_unit_universal_zeroUnit :
    ¬ ∀ (A : (IndexingSet.univ : IndexingSet Plane))
      (K : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet Plane))
      (φ : ShiftDesuspensionHom A (∞ : Sphere 0) K.obj),
      ∃! ψ : planeSphereFamily.spectrum A ⟶ K,
        ∀ L hAL, (ψ.hom.map L).comp ((zeroUnit A).map L hAL) = φ.map L hAL :=
  fun hall =>
    not_unit_universal_zeroUnit botIdx (unitBotOrth 1)
      (hall botIdx)

/-- The clause `rho_unit` for `planeSphereFamily` is false for `ρ_{A,B}(g, a) = -(a + g)`. -/
theorem planeSphereFamily_not_rho_unit_negRho :
    ¬ ∀ (A B : (IndexingSet.univ : IndexingSet Plane)) (hAB : A.1 ≤ B.1)
      (L : (IndexingSet.univ : IndexingSet Plane)) (hBL : B.1 ≤ L.1)
      (b : ↥(L.1 ⊓ B.1ᗮ)) (s : ↥(B.1 ⊓ A.1ᗮ))
      (t : ↥(L.1 ⊓ A.1ᗮ)) (y : Sphere 0), (t : Plane) = b + s →
      (negRho A B hAB).map L
          ((planeSphereFamily.unit B).map L hBL (OnePoint.some b, y),
            OnePoint.some s) =
        (planeSphereFamily.unit A).map L (hAB.trans hBL) (OnePoint.some t, y) :=
  fun hall =>
    not_rho_unit_negRho botIdx (unitBotOrth 1) (unitBotOrth_ne_zero 1)
      (hall botIdx botIdx le_rfl botIdx le_rfl)

/-- The clause `rho_universal` for `planeIsoFamily` is false once the zero map takes the place of
`ρ_{A,B}`. -/
theorem planeIsoFamily_not_rho_universal_zeroRho :
    ¬ ∀ A B : (IndexingSet.univ : IndexingSet Plane), A.1 ≤ B.1 →
      ∀ (K : Spectrum.{0, 0}
          (IndexingSet.univ : IndexingSet (EuclideanSpace ℝ (Fin 3))))
        (φ : SpacePairingHom (planeIsoFamily.spectrum B).obj
          (∞ : OnePoint ↥(B.1 ⊓ A.1ᗮ)) K.obj),
        ∃! ψ : planeIsoFamily.spectrum A ⟶ K,
          ∀ L, (ψ.hom.map L).comp
            ((zeroRho
              (W' := IndexingSet.mapIsometry planeIsometry B)
              (V' := IndexingSet.mapIsometry planeIsometry A)).map L) = φ.map L :=
  fun hall =>
    not_rho_universal_zeroRho _ _ unitMapBotOrth
      (hall botIdx botIdx le_rfl)

/-- The clause `rho_self` for `planeIsoFamily` is false for `ρ_{A,B}(g, a) = -(f a + g)`. -/
theorem planeIsoFamily_not_rho_self_negIsoRho :
    ¬ ∀ (A : (IndexingSet.univ : IndexingSet Plane))
      (L : (IndexingSet.univ : IndexingSet (EuclideanSpace ℝ (Fin 3)))) r,
      (negIsoRho planeIsometry A A le_rfl).map L (r, OnePoint.some 0) = r :=
  fun hall =>
    not_rho_self_negIsoRho planeIsometry botIdx
      unitMapBotOrth unitMapBotOrth_ne_zero (hall botIdx)

/-- The clause `rho_trans` for `planeIsoFamily` is false for `ρ_{A,B}(g, a) = -(f a + g)`. -/
theorem planeIsoFamily_not_rho_trans_negIsoRho :
    ¬ ∀ (A B C : (IndexingSet.univ : IndexingSet Plane))
      (hAB : A.1 ≤ B.1) (hBC : B.1 ≤ C.1)
      (L : (IndexingSet.univ : IndexingSet (EuclideanSpace ℝ (Fin 3)))) r
      (s : ↥(B.1 ⊓ A.1ᗮ)) (t : ↥(C.1 ⊓ B.1ᗮ)),
      (negIsoRho planeIsometry A B hAB).map L
          ((negIsoRho planeIsometry B C hBC).map L (r, OnePoint.some t),
            OnePoint.some s) =
        (negIsoRho planeIsometry A C (hAB.trans hBC)).map L
          (r, OnePoint.some ⟨s + t,
            add_mem (hBC s.2.1) t.2.1,
            add_mem s.2.2 (Submodule.orthogonal_le hAB t.2.2)⟩) :=
  fun hall =>
    not_rho_trans_negIsoRho planeIsometry botIdx
      unitMapBotOrth unitMapBotOrth_ne_zero
      (hall botIdx botIdx botIdx le_rfl le_rfl)

/-- The clause `unit_universal` for `planeIsoFamily` is false once the zero unit takes the place
of `η_A`. -/
theorem planeIsoFamily_not_unit_universal_zeroUnit :
    ¬ ∀ (A : (IndexingSet.univ : IndexingSet Plane))
      (K : Spectrum.{0, 0}
        (IndexingSet.univ : IndexingSet (EuclideanSpace ℝ (Fin 3))))
      (φ : ShiftDesuspensionHom
        (IndexingSet.mapIsometry planeIsometry A) (∞ : Sphere 0) K.obj),
      ∃! ψ : planeIsoFamily.spectrum A ⟶ K,
        ∀ L hAL,
          (ψ.hom.map L).comp
              ((zeroUnit (IndexingSet.mapIsometry planeIsometry A)).map L hAL) =
            φ.map L hAL :=
  fun hall =>
    not_unit_universal_zeroUnit _ unitMapBotOrth
      (hall botIdx)

/-- The clause `rho_unit` for `planeIsoFamily` is false for `ρ_{A,B}(g, a) = -(f a + g)`. -/
theorem planeIsoFamily_not_rho_unit_negIsoRho :
    ¬ ∀ (A B : (IndexingSet.univ : IndexingSet Plane)) (hAB : A.1 ≤ B.1)
      (L : (IndexingSet.univ : IndexingSet (EuclideanSpace ℝ (Fin 3))))
      (hBL : (IndexingSet.mapIsometry planeIsometry B).1 ≤ L.1)
      (b : ↥(L.1 ⊓ (IndexingSet.mapIsometry planeIsometry B).1ᗮ))
      (s : ↥(B.1 ⊓ A.1ᗮ))
      (t : ↥(L.1 ⊓ (IndexingSet.mapIsometry planeIsometry A).1ᗮ))
      (y : Sphere 0), (t : EuclideanSpace ℝ (Fin 3)) = b + planeIsometry s →
      (negIsoRho planeIsometry A B hAB).map L
          ((planeIsoFamily.unit B).map L hBL (OnePoint.some b, y),
            OnePoint.some s) =
        (planeIsoFamily.unit A).map L
          ((Submodule.map_mono hAB).trans hBL) (OnePoint.some t, y) :=
  fun hall =>
    not_rho_unit_negIsoRho planeIsometry botIdx
      unitMapBotOrth unitMapBotOrth_ne_zero
      (hall botIdx botIdx le_rfl _ le_rfl)

/-- The clause `app_rho` for `planeNegHom` is false at `0 ⊆ ℝ²` if each map `c ↦ -c` is exchanged
for `c ↦ c`, that is, for `-1` followed by a further `c ↦ -c`. -/
theorem planeNegHom_not_app_rho :
    ¬ ∀ (A B : (IndexingSet.univ : IndexingSet Plane)) (hAB : A.1 ≤ B.1)
      (L : (IndexingSet.univ : IndexingSet Plane)) z,
      (negEquivApp (LinearIsometryEquiv.neg ℝ) A).hom.map L
          ((planeObj.rho A B hAB).map L z) =
        ((ofIsometrySZero
          (LinearIsometryEquiv.neg ℝ :
            Plane ≃ₗᵢ[ℝ] Plane).toLinearIsometry).rho A B hAB).map L
          ((negEquivApp (LinearIsometryEquiv.neg ℝ) B).hom.map L z.1, z.2) :=
  fun hall =>
    not_app_rho_negEquivApp (LinearIsometryEquiv.neg ℝ) botIdx topIdx le_top
      unitTopBot unitTopBot_ne_zero (hall botIdx topIdx le_top)

/-- The member of the indexing set given by the line `ℝ e₀` in the plane. -/
def lineIdx :
    (IndexingSet.univ : IndexingSet Plane) :=
  ⟨ℝ ∙ EuclideanSpace.single 0 1,
    show FiniteDimensional ℝ
        (ℝ ∙ (EuclideanSpace.single 0 1 : Plane)) from
      inferInstance⟩

/-- The second basis vector `e₁` lies off the line `ℝ e₀`. -/
theorem single_one_not_mem_lineIdx : (EuclideanSpace.single 1 1 : Plane) ∉ lineIdx.1 := by
  intro hline
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hline
  have hsecond := congrArg (fun w : Plane => w 1) hc
  simp at hsecond

/-- The scaling factor of a pair `A`, `B`: it is `2` for `0 ⊆ ℝ²`, where it acts on `S^{ℝ²-0}`,
and `1` for all other pairs. -/
def tScale
    (A B : (IndexingSet.univ : IndexingSet Plane)) : ℝ :=
  open Classical in
    if A.1 = ⊥ ∧ B.1 = ⊤ then 2 else 1

/-- The scaling factor never vanishes. -/
theorem tScale_ne_zero
    (A B : (IndexingSet.univ : IndexingSet Plane)) :
    tScale A B ≠ 0 := by
  unfold tScale
  split_ifs <;> norm_num

/-- The self-map of `S^{B-A}` that multiplies by `t = tScale A B`, i.e. `a ↦ t a`. -/
def scaleS
    (A B : (IndexingSet.univ : IndexingSet Plane)) :
    C(OnePoint ↥(B.1 ⊓ A.1ᗮ), OnePoint ↥(B.1 ⊓ A.1ᗮ)) :=
  ⟨(Homeomorph.smulOfNeZero
      (tScale A B) (tScale_ne_zero A B)).onePointCongr,
    (Homeomorph.smulOfNeZero
      (tScale A B) (tScale_ne_zero A B)).onePointCongr.continuous⟩

/-- The pairing `Σ^∞_B S⁰ ∧ S^{B-A} → Σ^∞_A S⁰` given by `(g, a) ↦ t a + g(-)`, where
`t = tScale A B`. -/
def scaleRho
    (A B : (IndexingSet.univ : IndexingSet Plane)) (hAB : A.1 ≤ B.1) :
    SpacePairingHom
      (cofreePre Plane (∞ : OnePoint ↥(B.1ᗮ)))
      (∞ : OnePoint ↥(B.1 ⊓ A.1ᗮ))
      (cofreePre Plane (∞ : OnePoint ↥(A.1ᗮ))) :=
  cofreeSmash _ _
    ((sphereAdd A B hAB).comp <|
      (ContinuousMap.id _).prodMap (scaleS A B))
    (fun _ => rfl) fun b => sphereAdd_infty_right A B hAB b

/-- The clause `rho_self` survives the rescaling: `ρ_{A,A}(r, 0) = r` for `scaleRho`. -/
theorem planeObj_rho_self_scaleRho
    (A L : (IndexingSet.univ : IndexingSet Plane)) (r) :
    (scaleRho A A le_rfl).map L (r, OnePoint.some 0) = r := by
  refine Subtype.ext (ContinuousMap.ext fun y => ?_)
  show sphereAdd A A le_rfl (r.1 y, scaleS A A (OnePoint.some 0)) = r.1 y
  generalize r.1 y = w
  induction w using OnePoint.rec with
  | infty => rfl
  | coe w =>
    refine congrArg OnePoint.some ?_
    refine Subtype.ext ?_
    show tScale A A • (0 : Plane) + w = w
    rw [smul_zero, zero_add]

/-- The clause `rho_trans` for `planeObj` is false for `ρ_{A,B}(g, a) = t a + g`, where `t = 2` for
the pair `0 ⊆ ℝ²` and `t = 1` for all others. Here `rho_self` is still true
(`planeObj_rho_self_scaleRho`), while `rho_trans` breaks along `0 ⊆ ℝ e₀ ⊆ ℝ²` at the vectors `e₀`
and `e₁`, because `e₀ + e₁ ≠ 2 (e₀ + e₁)`. -/
theorem planeObj_not_rho_trans_scaleRho :
    ¬ ∀ (A B C : (IndexingSet.univ : IndexingSet Plane))
      (hAB : A.1 ≤ B.1) (hBC : B.1 ≤ C.1)
      (L : (IndexingSet.univ : IndexingSet Plane)) r
      (s : ↥(B.1 ⊓ A.1ᗮ)) (t : ↥(C.1 ⊓ B.1ᗮ)),
      (scaleRho A B hAB).map L
          ((scaleRho B C hBC).map L (r, OnePoint.some t), OnePoint.some s) =
        (scaleRho A C (hAB.trans hBC)).map L
          (r, OnePoint.some ⟨s + t,
            add_mem (hBC s.2.1) t.2.1,
            add_mem s.2.2 (Submodule.orthogonal_le hAB t.2.2)⟩) := by
  intro hall
  -- only the pair `0 ⊆ ℝ²` is rescaled, as the line lies strictly between
  have hne_top : lineIdx.1 ≠ ⊤ := fun htop =>
    single_one_not_mem_lineIdx (htop ▸ Submodule.mem_top)
  have hne_bot : lineIdx.1 ≠ ⊥ := fun hbot =>
    unitBotOrth_ne_zero 1 (Subtype.ext
      ((Submodule.mem_bot ℝ).1 (hbot ▸ Submodule.mem_span_singleton_self _)))
  have hlower : ¬ ((botIdx : (IndexingSet.univ : IndexingSet Plane)).1 = ⊥ ∧
      lineIdx.1 = ⊤) := fun hc => hne_top hc.2
  have hupper : ¬ (lineIdx.1 = ⊥ ∧
      (topIdx : (IndexingSet.univ : IndexingSet Plane)).1 = ⊤) := fun hc => hne_bot hc.1
  have hscale₁ : tScale botIdx lineIdx = 1 := if_neg hlower
  have hscale₂ : tScale lineIdx topIdx = 1 := if_neg hupper
  have hscale₃ : tScale botIdx topIdx = 2 := if_pos ⟨rfl, rfl⟩
  have horth : (EuclideanSpace.single 1 1 : Plane) ∈ lineIdx.1ᗮ := by
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_
    simp only [EuclideanSpace.inner_single_left, PiLp.single_eq_of_ne, Fin.isValue,
      conj_trivial, mul_zero, ne_eq, zero_ne_one, not_false_eq_true]
  have hpair := hall botIdx lineIdx topIdx bot_le le_top topIdx
    (topPt topIdx 0)
    ⟨EuclideanSpace.single 0 1,
      Submodule.mem_span_singleton_self _, (unitBotOrth 1).2⟩
    ⟨EuclideanSpace.single 1 1, Submodule.mem_top, horth⟩
  -- evaluate at the point `0`
  have hval := congrArg
    (fun g : (cofreePre Plane (∞ : OnePoint
        ↥((botIdx : (IndexingSet.univ : IndexingSet Plane)).1ᗮ))).space topIdx =>
      g.1 (OnePoint.some 0)) hpair
  have hvec :
      tScale botIdx lineIdx • (EuclideanSpace.single 0 1 : Plane)
          + (tScale lineIdx topIdx • (EuclideanSpace.single 1 1 : Plane) + 0)
        = tScale botIdx topIdx
            • ((EuclideanSpace.single 0 1 : Plane) + EuclideanSpace.single 1 1) + 0 :=
    congrArg Subtype.val (OnePoint.coe_injective hval)
  rw [hscale₁, hscale₂, hscale₃] at hvec
  -- in the zeroth coordinate this says `1 = 2`
  have hfirst := congrArg (fun w : Plane => w 0) hvec
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same, PiLp.single_eq_of_ne,
    Fin.isValue, one_smul, smul_add, smul_eq_mul, add_zero, mul_one, mul_zero,
    ne_eq, zero_ne_one, not_false_eq_true, OfNat.one_ne_ofNat] at hfirst

/-- The vector `f e₀ ∈ ℝ³`, `f = planeIsometry`, regarded as an element of `(f 0)ᗮ`. -/
def planeIsometryUnit :
    ↥((IndexingSet.mapIsometry planeIsometry
      (botIdx : (IndexingSet.univ : IndexingSet Plane))).1ᗮ) :=
  ⟨planeIsometry (EuclideanSpace.single 0 1),
    by
      change _ ∈ (Submodule.map planeIsometry.toLinearMap (⊥ : Submodule ℝ Plane))ᗮ
      rw [Submodule.map_bot, Submodule.bot_orthogonal_eq_top]
      exact Submodule.mem_top⟩

/-- First theorem at `planeIsoFamily`. In EKMM, Rings, modules, and algebras, p. 226, one has
`E_f(X)_V = Σ^∞_{fV} X`, with structure maps `Σ^{W-V} Σ^∞_{fW} X ≅ Σ^∞_{fV} X`. For `E_f(S⁰)` on
the top level `ℝ³`, the map `ρ_{0,ℝ²}` takes the point `0 ↦ 0` of `E_{ℝ²}` paired with
`e₀ ∈ S^{ℝ²-0}` to the point `0 ↦ f e₀` of `E_0`, so the value depends on the isometry. -/
theorem planeIsoFamily_rho_topPt :
    ((planeIsoFamily.rho
        botIdx topIdx le_top).map topIdx
      (topPt (IndexingSet.mapIsometry planeIsometry topIdx) 0,
        OnePoint.some unitTopBot)).1 (OnePoint.some 0) =
      OnePoint.some planeIsometryUnit := by
  have hadd : planeIsometry (EuclideanSpace.single 0 1) + (0 : EuclideanSpace ℝ (Fin 3)) =
      planeIsometry (EuclideanSpace.single 0 1) := add_zero _
  exact congrArg OnePoint.some (Subtype.ext hadd)

section CompetitorsUnit

variable {U : Type}
  [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U]

/-- The antipode `a ↦ -a` as a self-homeomorphism of `S^{B-A}`. -/
def negDiff
    (A B : (IndexingSet.univ : IndexingSet U)) :
    OnePoint ↥(B.1 ⊓ A.1ᗮ) ≃ₜ
      OnePoint ↥(B.1 ⊓ A.1ᗮ) :=
  Homeomorph.onePointCongr (Homeomorph.neg ↥(B.1 ⊓ A.1ᗮ))

omit [FiniteDimensional ℝ U] in
/-- Suppose every map that is constant on the wedge factors through `q`. Then the same is true
of `q` precomposed with `a ↦ -a` on the sphere coordinate. -/
theorem factors_comp_negDiff {P Q : Type}
    (A B : (IndexingSet.univ : IndexingSet U))
    (q : P × OnePoint ↥(B.1 ⊓ A.1ᗮ) → Q) (p₀ : P)
    (hq : ∀ {S : Type} (F : P × OnePoint ↥(B.1 ⊓ A.1ᗮ) → S) (c : S),
      (∀ z, (z.1 = p₀ ∨ z.2 = ∞) → F z = c) →
        Function.FactorsThrough F q)
    {S : Type} (F : P × OnePoint ↥(B.1 ⊓ A.1ᗮ) → S) (c : S)
    (hF : ∀ z, (z.1 = p₀ ∨ z.2 = ∞) → F z = c) :
    Function.FactorsThrough F
      (fun z => q (z.1, negDiff A B z.2)) := by
  have hconst : ∀ z : P × OnePoint ↥(B.1 ⊓ A.1ᗮ), (z.1 = p₀ ∨ z.2 = ∞) →
      F (z.1, (negDiff A B).symm z.2) = c := by
    rintro ⟨x, b⟩ (hx | hb)
    · exact hF _ (Or.inl hx)
    · subst hb
      exact hF _ (Or.inr rfl)
  have hthrough := hq (fun z => F (z.1, (negDiff A B).symm z.2)) c hconst
  intro z w hzw
  have hback : F (z.1, (negDiff A B).symm (negDiff A B z.2)) =
      F (w.1, (negDiff A B).symm (negDiff A B w.2)) := hthrough hzw
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at hback
  exact hback

/-- The map `S^{U-B} ∧ S^{B-A} → S^{U-A}`, `(c, a) ↦ -a + c`. -/
def subAdd
    (A B : (IndexingSet.univ : IndexingSet U)) (hAB : A.1 ≤ B.1) :
    C(OnePoint ↥(B.1ᗮ) × OnePoint ↥(B.1 ⊓ A.1ᗮ),
      OnePoint ↥(A.1ᗮ)) :=
  (sphereAdd A B hAB).comp <|
    (ContinuousMap.id _).prodMap
      ⟨negDiff A B, (negDiff A B).continuous⟩

/-- The map `subAdd` is a topological quotient map. -/
theorem isQuotientMap_subAdd
    (A B : (IndexingSet.univ : IndexingSet U)) (hAB : A.1 ≤ B.1) :
    IsQuotientMap (subAdd A B hAB) := by
  have honto : Function.Surjective (subAdd A B hAB) :=
    (surjective_sphereAdd A B hAB).comp
      (Function.surjective_id.prodMap (negDiff A B).surjective)
  have hcts := (subAdd A B hAB).continuous
  exact hcts.isClosedMap.isQuotientMap hcts honto

variable (U) in
/-- A competitor to `E(S⁰)`: the spectra `Σ^∞_A S⁰` are unchanged, and `ρ_{A,B}(g, a)` is
`-a + g(-)` where `E(S⁰)` has `a + g(-)`. The clauses `rho_universal`, `rho_self` and `rho_trans`
all hold, so this is an object of `S(U; U)`. -/
def subFamily :
    SpectrumFamily.{0, 0, 0} U U where
  spectrum A := cofreeSpectrum U (∞ : OnePoint ↥(A.1ᗮ))
  rho A B hAB :=
    cofreeSmash (∞ : OnePoint ↥(B.1ᗮ)) (∞ : OnePoint ↥(A.1ᗮ))
      (subAdd A B hAB) (fun _ => rfl)
      (fun b => sphereAdd_infty_right A B hAB b)
  rho_universal A B hAB K φ :=
    cofreeSmash_universal _ _ _ _ _ (isQuotientMap_subAdd A B hAB)
      (fun F c hF => factors_comp_negDiff A B (sphereAdd A B hAB) ∞
        (fun F' c' hF' => factorsThrough_smashExt (injective_addMap A B hAB) F' c' hF')
        F c hF) K φ
  rho_self A L r := Subtype.ext (ContinuousMap.ext fun y => by
    show sphereAdd A A le_rfl (r.1 y, negDiff A A (OnePoint.some 0)) = r.1 y
    generalize r.1 y = w
    induction w using OnePoint.rec with
    | infty => rfl
    | coe w =>
      refine congrArg OnePoint.some ?_
      refine Subtype.ext ?_
      show -(0 : U) + (w : U) = w
      rw [neg_zero, zero_add])
  rho_trans A B C hAB hBC L r s t := Subtype.ext (ContinuousMap.ext fun y => by
    show sphereAdd A B hAB
        (sphereAdd B C hBC (r.1 y, negDiff B C (OnePoint.some t)),
          negDiff A B (OnePoint.some s)) =
      sphereAdd A C (hAB.trans hBC)
        (r.1 y, negDiff A C (OnePoint.some ⟨s + t,
          add_mem (hBC s.2.1) t.2.1,
          add_mem s.2.2 (Submodule.orthogonal_le hAB t.2.2)⟩))
    generalize r.1 y = w
    induction w using OnePoint.rec with
    | infty => rfl
    | coe w =>
      refine congrArg OnePoint.some ?_
      refine Subtype.ext ?_
      show -(s : U) + (-(t : U) + (w : U)) = -((s : U) + t) + w
      abel)

variable {U' : Type}
  [NormedAddCommGroup U']
  [InnerProductSpace ℝ U']
  [FiniteDimensional ℝ U']
  (f : U →ₗᵢ[ℝ] U')

open IndexingSet (mapIsometry)

/-- The map `S^{U'-fB} ∧ S^{B-A} → S^{U'-fA}`, `(c, a) ↦ f(-a) + c`. -/
def isoSubAdd
    (A B : (IndexingSet.univ : IndexingSet U)) (hAB : A.1 ≤ B.1) :
    C(OnePoint ↥((mapIsometry f B).1ᗮ) ×
        OnePoint ↥(B.1 ⊓ A.1ᗮ),
      OnePoint ↥((mapIsometry f A).1ᗮ)) :=
  (isoAdd f A B hAB).comp <|
    (ContinuousMap.id _).prodMap
      ⟨negDiff A B, (negDiff A B).continuous⟩

omit [FiniteDimensional ℝ U] in
/-- The map `isoSubAdd` is a topological quotient map. -/
theorem isQuotientMap_isoSubAdd
    (A B : (IndexingSet.univ : IndexingSet U)) (hAB : A.1 ≤ B.1) :
    IsQuotientMap (isoSubAdd f A B hAB) := by
  have honto : Function.Surjective (isoSubAdd f A B hAB) :=
    (isQuotientMap_isoAdd f A B hAB).surjective.comp
      (Function.surjective_id.prodMap (negDiff A B).surjective)
  have hcts := (isoSubAdd f A B hAB).continuous
  exact hcts.isClosedMap.isQuotientMap hcts honto

/-- A competitor to `E_f(S⁰)`: the spectra `Σ^∞_{fA} S⁰` are unchanged, and `ρ_{A,B}(g, a)` is
`f(-a) + g(-)` where `E_f(S⁰)` has `f a + g(-)`. The clauses `rho_universal`, `rho_self` and
`rho_trans` all hold, so this is an object of `S(U'; U)`. -/
def isoSubFamily :
    SpectrumFamily.{0, 0, 0} U U' where
  spectrum A :=
    cofreeSpectrum U' (∞ : OnePoint ↥((mapIsometry f A).1ᗮ))
  rho A B hAB :=
    cofreeSmash
      (∞ : OnePoint ↥((mapIsometry f B).1ᗮ))
      (∞ : OnePoint ↥((mapIsometry f A).1ᗮ))
      (isoSubAdd f A B hAB) (fun _ => rfl)
      (fun b => sphereAdd_infty_right _ _ _ b)
  rho_universal A B hAB K φ :=
    cofreeSmash_universal _ _ _ _ _ (isQuotientMap_isoSubAdd f A B hAB)
      (fun F c hF => factors_comp_negDiff A B (isoAdd f A B hAB) ∞
        (fun F' c' hF' => isoAdd_factors f A B hAB F' c' hF')
        F c hF) K φ
  rho_self A L r := Subtype.ext (ContinuousMap.ext fun y => by
    show isoAdd f A A le_rfl (r.1 y, negDiff A A (OnePoint.some 0)) = r.1 y
    generalize r.1 y = w
    induction w using OnePoint.rec with
    | infty => rfl
    | coe w =>
      refine congrArg OnePoint.some ?_
      refine Subtype.ext ?_
      show f (-(0 : U)) + (w : U') = w
      rw [neg_zero, map_zero, zero_add])
  rho_trans A B C hAB hBC L r s t := Subtype.ext (ContinuousMap.ext fun y => by
    show isoAdd f A B hAB
        (isoAdd f B C hBC (r.1 y, negDiff B C (OnePoint.some t)),
          negDiff A B (OnePoint.some s)) =
      isoAdd f A C (hAB.trans hBC)
        (r.1 y, negDiff A C (OnePoint.some ⟨s + t,
          add_mem (hBC s.2.1) t.2.1,
          add_mem s.2.2 (Submodule.orthogonal_le hAB t.2.2)⟩))
    generalize r.1 y = w
    induction w using OnePoint.rec with
    | infty => rfl
    | coe w =>
      refine congrArg OnePoint.some ?_
      refine Subtype.ext ?_
      show f (-(s : U)) + (f (-(t : U)) + (w : U')) = f (-((s : U) + t)) + w
      rw [map_neg, map_neg, map_neg, map_add]
      abel)

end CompetitorsUnit

/-- The clause `rho_unit` for `planeSphereFamily`, in isolation: `subFamily ℝ²` shares its spectra
and units with `E(S⁰)` over `ℝ²`, so `unit_universal` is the one of `planeSphereFamily`, and it
satisfies `rho_universal`, `rho_self` and `rho_trans`, being an object of `S(ℝ²; ℝ²)`. Its
`ρ_{A,B}(g, a) = -a + g` nevertheless violates `rho_unit` at `0 ⊆ ℝ² = L` with `b = 0` and
`s = t = e₀`, since `-e₀ ≠ e₀`. -/
theorem planeSphereFamily_not_rho_unit_subFamily :
    ¬ ∀ (A B : (IndexingSet.univ : IndexingSet Plane)) (hAB : A.1 ≤ B.1)
      (L : (IndexingSet.univ : IndexingSet Plane)) (hBL : B.1 ≤ L.1)
      (b : ↥(L.1 ⊓ B.1ᗮ)) (s : ↥(B.1 ⊓ A.1ᗮ))
      (t : ↥(L.1 ⊓ A.1ᗮ)) (y : Sphere 0), (t : Plane) = b + s →
      ((subFamily Plane).rho A B hAB).map L
          ((planeSphereFamily.unit B).map L hBL (OnePoint.some b, y),
            OnePoint.some s) =
        (planeSphereFamily.unit A).map L (hAB.trans hBL) (OnePoint.some t, y) := by
  intro hall
  have hpair := hall botIdx topIdx le_top topIdx le_rfl
    0 unitTopBot
    ⟨EuclideanSpace.single 0 1,
      Submodule.mem_top, (unitBotOrth 1).2⟩
    sZeroOne (zero_add _).symm
  have hval := congrArg
    (fun g : (cofreePre Plane (∞ : OnePoint
        ↥((botIdx : (IndexingSet.univ : IndexingSet Plane)).1ᗮ))).space topIdx =>
      g.1 (OnePoint.some 0)) hpair
  have hvec : -(EuclideanSpace.single 0 1 : Plane) + ((0 : Plane) + 0) =
      EuclideanSpace.single 0 1 + 0 := congrArg Subtype.val (OnePoint.coe_injective hval)
  have hfix : -(EuclideanSpace.single 0 1 : Plane) = EuclideanSpace.single 0 1 := by
    simpa only [add_zero] using hvec
  exact unitTopBot_ne_zero (Subtype.ext (eq_zero_of_neg_eq hfix))

/-- The clause `rho_unit` for `planeIsoFamily`, in isolation and with `f = planeIsometry` playing
a role: `isoSubFamily f` shares its spectra and units with `E_f(S⁰)`, so `unit_universal` is the
one of `planeIsoFamily`, and it satisfies `rho_universal`, `rho_self` and `rho_trans`, being an
object of `S(ℝ³; ℝ²)`. Its `ρ_{A,B}(g, a) = f(-a) + g` nevertheless violates `rho_unit` at
`0 ⊆ ℝ²` and `L = ℝ³` with `b = 0`, `s = e₀` and `t = f e₀`: the clause would give
`f(-e₀) = f e₀`, but `f` is injective and `-e₀ ≠ e₀`. -/
theorem planeIsoFamily_not_rho_unit_isoSubFamily :
    ¬ ∀ (A B : (IndexingSet.univ : IndexingSet Plane)) (hAB : A.1 ≤ B.1)
      (L : (IndexingSet.univ : IndexingSet (EuclideanSpace ℝ (Fin 3))))
      (hBL : (IndexingSet.mapIsometry planeIsometry B).1 ≤ L.1)
      (b : ↥(L.1 ⊓
        (IndexingSet.mapIsometry planeIsometry B).1ᗮ))
      (s : ↥(B.1 ⊓ A.1ᗮ))
      (t : ↥(L.1 ⊓
        (IndexingSet.mapIsometry planeIsometry A).1ᗮ))
      (y : Sphere 0), (t : EuclideanSpace ℝ (Fin 3)) = b + planeIsometry s →
      ((isoSubFamily planeIsometry).rho A B hAB).map L
          ((planeIsoFamily.unit B).map L hBL (OnePoint.some b, y),
            OnePoint.some s) =
        (planeIsoFamily.unit A).map L
          ((Submodule.map_mono hAB).trans hBL) (OnePoint.some t, y) := by
  intro hall
  have hpair := hall botIdx topIdx le_top topIdx (le_topIdx _)
    0 unitTopBot
    ⟨planeIsometry (EuclideanSpace.single 0 1),
      Submodule.mem_top, planeIsometryUnit.2⟩
    sZeroOne (zero_add _).symm
  -- evaluate both sides at the origin of the sphere
  have hval := congrArg
    (fun g : (cofreePre (EuclideanSpace ℝ (Fin 3))
        (∞ : OnePoint
          ↥((IndexingSet.mapIsometry planeIsometry botIdx).1ᗮ))).space
        topIdx =>
      g.1 (OnePoint.some 0)) hpair
  have hsum :
      planeIsometry (-(EuclideanSpace.single 0 1 : Plane)) +
          ((0 : EuclideanSpace ℝ (Fin 3)) + 0) =
        planeIsometry (EuclideanSpace.single 0 1) + 0 :=
    congrArg Subtype.val (OnePoint.coe_injective hval)
  have himg : planeIsometry (-(EuclideanSpace.single 0 1 : Plane)) =
      planeIsometry (EuclideanSpace.single 0 1) := by
    simpa only [add_zero] using hsum
  have hfix : -(EuclideanSpace.single 0 1 : Plane) = EuclideanSpace.single 0 1 :=
    planeIsometry.injective himg
  exact unitTopBot_ne_zero (Subtype.ext (eq_zero_of_neg_eq hfix))

end Spectrum.Tame
end HT.Witnesses.AlgebraicTopology

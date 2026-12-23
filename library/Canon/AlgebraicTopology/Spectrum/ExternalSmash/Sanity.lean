import Canon.AlgebraicTopology.Spectrum.ExternalSmash
import Canon.AlgebraicTopology.Spectrum.SmashProduct.Widening.Agreement
import Canon.AlgebraicTopology.Spectrum.Spectrification.Sanity
import Canon.Lemmas.Spectrum.CofreeIndiscreteSpectrum
import Canon.Lemmas.Spectrum.ExternalPairing
import Mathlib.CategoryTheory.Adjunction.Basic

noncomputable section

namespace CoordinateFree.ExternalSmashSanity

open CategoryTheory OnePoint Topology WithLp

universe u

open IndexingSet Prespectrum

variable {U U' : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup U']
  [InnerProductSpace ℝ U']

/-- The orthogonal sum of two universes is a universe. -/
theorem isUniverse_sum [IsUniverse U] [IsUniverse U'] : IsUniverse (WithLp 2 (U × U')) :=
  inferInstance

/-- A member `V × W` of the rectangles has the factors `V` and `W`. -/
theorem left_right_prodMk (V : (univ : IndexingSet U)) (W : (univ : IndexingSet U')) :
    (left (prodMk V W)).1 = V.1 ∧ (right (prodMk V W)).1 = W.1 := by
  constructor
  · refine le_antisymm ?_ fun v hv => ⟨toLp 2 (v, 0), ⟨hv, W.1.zero_mem⟩, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hz.1
  · refine le_antisymm ?_ fun w hw => ⟨toLp 2 (0, w), ⟨V.1.zero_mem, hw⟩, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2

/-- The diagonal of `ℝ × ℝ` is not a rectangle. -/
theorem diagonal_not_mem :
    Submodule.span ℝ {toLp 2 ((1 : ℝ), (1 : ℝ))} ∉ (rectangles ℝ ℝ).carrier := by
  intro h
  have h₁ : toLp 2 ((1 : ℝ), (1 : ℝ)) ∈
      Submodule.span ℝ {toLp 2 ((1 : ℝ), (1 : ℝ))} := Submodule.subset_span rfl
  have h₂ : toLp 2 ((1 : ℝ), (0 : ℝ)) ∈ Submodule.span ℝ {toLp 2 ((1 : ℝ), (1 : ℝ))} :=
    (mem_rectangle_iff ⟨_, h⟩ _).2
      ⟨((mem_rectangle_iff ⟨_, h⟩ _).1 h₁).1, zero_mem _⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h₂
  have e₁ := congrArg WithLp.fst hc
  have e₂ := congrArg WithLp.snd hc
  simp at e₁ e₂
  simp [e₁] at e₂

section Prespectrum

variable (X X' : Prespectrum.{u, u} (univ : IndexingSet U))
  (Y Y' : Prespectrum.{u, u} (univ : IndexingSet U'))

/-- At `V × W` the points are the pairs, with exactly the wedge collapsed. -/
theorem space_points (P : rectangles U U') :
    (∀ q : ((Prespectrum.externalSmashFunctor U U').obj (X, Y)).space P,
      ∃ x y, q = smashMk _ _ x y) ∧
      ∀ (x x' : X.space (left P)) (y y' : Y.space (right P)),
        smashMk (X.base (left P)) (Y.base (right P)) x y = smashMk _ _ x' y' ↔
          (x = x' ∧ y = y') ∨
            ((x = X.base _ ∨ y = Y.base _) ∧ (x' = X.base _ ∨ y' = Y.base _)) := by
  refine ⟨fun q => Quotient.inductionOn q fun xy => ⟨xy.1, xy.2, rfl⟩, fun x x' y y' => ?_⟩
  refine ⟨fun h => ?_, fun h => Quotient.sound (h.imp (fun h => Prod.ext h.1 h.2) id)⟩
  exact (Quotient.exact h).imp (fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩) id

/-- The smash product has the compactly generated topology: a map out of it is continuous exactly
when it is continuous on compact Hausdorff spaces mapping into the two factors. -/
theorem space_topology (P : rectangles U U') {Z : Type*} [TopologicalSpace Z]
    (F : ((Prespectrum.externalSmashFunctor U U').obj (X, Y)).space P → Z) :
    Continuous F ↔ ∀ (S : CompHaus.{u}) (f : C(S, X.space (left P))) (g : C(S, Y.space (right P))),
      Continuous fun s => F (smashMk _ _ (f s) (g s)) := by
  refine ⟨fun hF S f g => hF.comp (continuous_smashMk_comp _ _ f.continuous g.continuous),
    fun h => ?_⟩
  exact (continuous_smash_prod (K := PUnit.{u + 1}) _ _ (fun p => F p.1) fun S f g =>
    (h S f g).comp continuous_fst).comp (continuous_id.prodMk (continuous_const (y := PUnit.unit)))

/-- For compact Hausdorff factors this is the usual topology: the quotient of the product. -/
theorem space_topology_of_compact (P : rectangles U U') [CompactSpace (X.space (left P))]
    [T2Space (X.space (left P))] [CompactSpace (Y.space (right P))]
    [T2Space (Y.space (right P))] :
    IsQuotientMap (fun p : X.space (left P) × Y.space (right P) =>
      (smashMk (X.base (left P)) (Y.base (right P)) p.1 p.2 :
        ((Prespectrum.externalSmashFunctor U U').obj (X, Y)).space P)) := by
  have hc : Continuous fun p : X.space (left P) × Y.space (right P) =>
      smashMk (X.base (left P)) (Y.base (right P)) p.1 p.2 :=
    continuous_smashMk_comp _ _ continuous_fst continuous_snd
  refine ((isQuotientMap_iff _).2 ⟨isCoinducing_iff.2 fun s => ⟨fun hs => ?_,
    fun hs => hs.preimage hc⟩, fun q => Quotient.inductionOn q fun xy => ⟨xy, rfl⟩⟩)
  exact isOpen_iff_continuous_mem.2 ((space_topology X Y P fun q => q ∈ s).2 fun S f g =>
    (isOpen_iff_continuous_mem.1 hs).comp (f.continuous.prodMk g.continuous))

/-- The value on spheres: `S^{V' - V} ∧ S^{W' - W}` is the sphere of the orthogonal complement of
`V × W` in `V' × W'`, by `(a, b) ↦ (a, b)`. -/
theorem sphere_smash_sphere (P P' : rectangles U U') :
    ∃ e : Smash (∞ : OnePoint ↥((left P').1 ⊓ (left P).1ᗮ))
        (∞ : OnePoint ↥((right P').1 ⊓ (right P).1ᗮ)) ≃ₜ OnePoint ↥(P'.1 ⊓ P.1ᗮ),
      ∀ a b, e (smashMk _ _ a b) = join (complementProd P P') (a, b) := by
  let SP := OnePoint ↥((left P').1 ⊓ (left P).1ᗮ)
  let SQ := OnePoint ↥((right P').1 ⊓ (right P).1ᗮ)
  let f : Smash (∞ : SP) (∞ : SQ) → OnePoint ↥(P'.1 ⊓ P.1ᗮ) :=
    Quotient.lift (join (complementProd P P')) fun z z' hz => by
      have key : ∀ w : SP × SQ, w.1 = ∞ ∨ w.2 = ∞ → join (complementProd P P') w = ∞ := by
        rintro ⟨a, b⟩ (rfl | rfl)
        exacts [join_infty_left _ b, join_infty_right _ a]
      rcases hz with rfl | ⟨hz, hz'⟩
      exacts [rfl, (key z hz).trans (key z' hz').symm]
  have hsurj : Function.Surjective f := fun c => by
    obtain ⟨w, rfl⟩ := join_surjective (complementProd P P') c
    exact ⟨smashMk _ _ w.1 w.2, rfl⟩
  have hinj : Function.Injective f := fun q q' => Quotient.inductionOn₂ q q' fun z z' hz =>
    Quotient.sound (eq_or_wedge_of_join_eq (complementProd P P') hz)
  have hf : Continuous f := (continuous_smash_prod (K := PUnit.{u + 1}) _ _ (fun p => f p.1)
    fun S φ ψ => (join (complementProd P P')).continuous.comp
      ((φ.continuous.comp continuous_fst).prodMk (ψ.continuous.comp continuous_fst))).comp
    (continuous_id.prodMk (continuous_const (y := PUnit.unit)))
  have hmk : Continuous fun w : SP × SQ => smashMk (∞ : SP) (∞ : SQ) w.1 w.2 :=
    continuous_smashMk_comp _ _ continuous_fst continuous_snd
  have hs : Function.Surjective fun w : SP × SQ => smashMk (∞ : SP) (∞ : SQ) w.1 w.2 :=
    fun q => Quotient.inductionOn q fun w => ⟨w, rfl⟩
  have : CompactSpace (Smash (∞ : SP) (∞ : SQ)) :=
    ⟨by rw [← hs.range_eq]; exact isCompact_range hmk⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hf,
    fun _ _ => rfl⟩

/-- The structure map at `(a, b)` is the smash product of the two structure maps. -/
theorem structureMap_apply (P P' : rectangles U U') (h : P.1 ≤ P'.1) (x : X.space (left P))
    (y : Y.space (right P)) (a : OnePoint ↥((left P').1 ⊓ (left P).1ᗮ))
    (b : OnePoint ↥((right P').1 ⊓ (right P).1ᗮ)) :
    ((Prespectrum.externalSmashFunctor U U').obj (X, Y)).structureMap P P' h
        (smashMk _ _ x y, join (complementProd P P') (a, b)) =
      smashMk _ _ (X.structureMap (left P) (left P') (left_mono h) (x, a))
        (Y.structureMap (right P) (right P') (right_mono h) (y, b)) :=
  smashPair_join X Y P P' h (x, y) a b

variable {X X' Y Y'} in
/-- Maps act factor by factor. -/
theorem map_apply (f : X ⟶ X') (g : Y ⟶ Y') (P : rectangles U U') (x : X.space (left P))
    (y : Y.space (right P)) :
    ((Prespectrum.externalSmashFunctor U U').map ((f, g) : (X, Y) ⟶ (X', Y'))).map P
        (smashMk _ _ x y) = smashMk _ _ (f.map (left P) x) (g.map (right P) y) :=
  rfl

end Prespectrum

variable (U U') in
/-- Restricted to the rectangles, the external smash product is the spectrification of
`V × W ↦ X V ∧ Y W`, naturally in `X` and `Y`. -/
def restrictIso :
    CoordinateFree.externalSmashFunctor U U' ⋙
        (Spectrum.restrictIndexingSetEquivalence (rectangles U U')).functor ≅
      (Prespectrum.IsSpectrum.{u, u} (A := univ)).ι.prod
          (Prespectrum.IsSpectrum.{u, u} (A := univ)).ι ⋙
        Prespectrum.externalSmashFunctor U U' ⋙ spectrificationFunctor (rectangles U U') :=
  NatIso.ofComponents (fun _ =>
    (Spectrum.restrictIndexingSetEquivalence (rectangles U U')).counitIso.app _) fun _ =>
      (Spectrum.restrictIndexingSetEquivalence (rectangles U U')).counitIso.hom.naturality _

/-- The external smash product `X ∧ Y` of two spectra. -/
abbrev smashSpectrum (X : Spectrum.{u, u} (univ : IndexingSet U))
    (Y : Spectrum.{u, u} (univ : IndexingSet U')) :
    Spectrum.{u, u} (univ : IndexingSet (WithLp 2 (U × U'))) :=
  (CoordinateFree.externalSmashFunctor U U').obj (X, Y)

/-- The universal property: maps out of `X ∧ Y` are maps from `(X ∧ Y)ᵖʳᵉ`. -/
def homEquiv (X : Spectrum.{u, u} (univ : IndexingSet U))
    (Y : Spectrum.{u, u} (univ : IndexingSet U'))
    (Z : Spectrum.{u, u} (univ : IndexingSet (WithLp 2 (U × U')))) :
    (smashSpectrum X Y ⟶ Z) ≃
      ((Prespectrum.externalSmashFunctor U U').obj (X.obj, Y.obj) ⟶
        ((Spectrum.restrictIndexingSetEquivalence (rectangles U U')).functor.obj Z).obj) :=
  ((Spectrum.restrictIndexingSetEquivalence (rectangles U U')).symm.toAdjunction.homEquiv _ _).trans
    ((spectrificationAdjunction (rectangles U U')).homEquiv _ _)

/-- A factor with one point at every level gives an initial external smash product. -/
theorem subsingleton_hom_of_trivial (X : Spectrum.{u, u} (univ : IndexingSet U))
    (Y : Spectrum.{u, u} (univ : IndexingSet U')) [∀ W, Subsingleton (Y.obj.space W)]
    (Z : Spectrum.{u, u} (univ : IndexingSet (WithLp 2 (U × U')))) :
    Subsingleton (smashSpectrum X Y ⟶ Z) := by
  refine ⟨fun f g => (homEquiv X Y Z).injective ?_⟩
  refine Prespectrum.Hom.ext (funext fun P => ContinuousMap.ext fun q => ?_)
  induction q using Quotient.inductionOn with
  | h xy =>
    have hq : smashMk (X.obj.base (left P)) (Y.obj.base (right P)) xy.1 xy.2 =
        ((Prespectrum.externalSmashFunctor U U').obj (X.obj, Y.obj)).base P :=
      smashMk_eq_base (Or.inr (Subsingleton.elim _ _))
    exact ((congrArg ((homEquiv X Y Z f).map P) hq).trans ((homEquiv X Y Z f).map_base P)).trans
      ((congrArg ((homEquiv X Y Z g).map P) hq).trans ((homEquiv X Y Z g).map_base P)).symm

/-- The first coordinate of a point orthogonal to `V × W`. -/
abbrev fstPerp (P : rectangles U U') (c : ↥P.1ᗮ) : ↥(left P).1ᗮ :=
  ⟨c.1.fst, ((mem_orthogonal_rectangle_iff P _).1 c.2).1⟩

/-- The second coordinate of a point orthogonal to `V × W`. -/
abbrev sndPerp (P : rectangles U U') (c : ↥P.1ᗮ) : ↥(right P).1ᗮ :=
  ⟨c.1.snd, ((mem_orthogonal_rectangle_iff P _).1 c.2).2⟩

variable (U U') in
/-- The pairing of cofree spectra: the product of two indicator functions. -/
def cofreePairing :
    (Prespectrum.externalSmashFunctor U U').obj
        ((Models.cofreeSpectrum univ).obj, (Models.cofreeSpectrum univ).obj) ⟶
      ((Spectrum.restrictIndexingSetEquivalence (rectangles U U')).functor.obj
        (Models.cofreeSpectrum univ)).obj where
  map P := ⟨Quotient.lift (fun fg c => fg.1 (fstPerp P c) && fg.2 (sndPerp P c)) (fun z z' hz => by
      rcases hz with rfl | ⟨hz, hz'⟩
      · rfl
      · funext c
        have key : ∀ fg : (Models.BoolFunctions (left P).1) × Models.BoolFunctions (right P).1,
            (fg.1 = (fun _ => false) ∨ fg.2 = fun _ => false) →
              (fg.1 (fstPerp P c) && fg.2 (sndPerp P c)) = false := by
          rintro fg (h | h) <;> simp [h]
        exact (key z hz).trans (key z' hz').symm), continuous_top⟩
  map_base P := rfl
  map_structureMap P P' h p := by
    obtain ⟨q, a⟩ := p
    induction q using Quotient.inductionOn with
    | h fg =>
      funext c
      induction a using OnePoint.rec with
      | infty => rfl
      | coe a => rfl

/-- A value against the mathematics: the product of indicator functions is a pairing of cofree
spectra, that is, a map `cofree ∧ cofree ⟶ cofree` taking the pair of `f` at `V` and `g` at `W` to
`(c₁, c₂) ↦ f c₁ ∧ g c₂` at `V × W`. -/
theorem cofree_cup :
    ∃ F : smashSpectrum (U := U) (U' := U') (Models.cofreeSpectrum univ)
        (Models.cofreeSpectrum univ) ⟶ Models.cofreeSpectrum univ,
      ∀ (P : rectangles U U') (f : Models.BoolFunctions (left P).1)
        (g : Models.BoolFunctions (right P).1) (c : ↥P.1ᗮ),
        (homEquiv _ _ _ F).map P (smashMk _ _ f g) c = (f (fstPerp P c) && g (sndPerp P c)) :=
  ⟨(homEquiv _ _ _).symm (cofreePairing U U'), fun P f g c =>
    congrFun (congrArg (fun q => q.map P (smashMk _ _ f g))
      ((homEquiv _ _ _).apply_symm_apply (cofreePairing U U'))) c⟩

/-- Over universes the external smash product of cofree spectra is not initial. -/
theorem cofree_smash_nontrivial [IsUniverse U] [IsUniverse U'] :
    Nontrivial ((CoordinateFree.externalSmashFunctor U U').obj
        (Models.cofreeSpectrum univ, Models.cofreeSpectrum univ) ⟶ Models.cofreeSpectrum univ) := by
  classical
  refine ⟨⟨(homEquiv _ _ _).symm (cofreePairing U U'),
    (homEquiv _ _ _).symm (Prespectrum.constHom _ _), fun h => ?_⟩⟩
  have h' := (homEquiv _ _ _).symm.injective h
  let P : rectangles U U' :=
    prodMk ⟨⊥, show FiniteDimensional ℝ (⊥ : Submodule ℝ U) from inferInstance⟩
      ⟨⊥, show FiniteDimensional ℝ (⊥ : Submodule ℝ U') from inferInstance⟩
  have h₀ := congrFun (congrArg (fun q => q.map P (smashMk _ _
    (Models.origin _ (left P)) (Models.origin _ (right P)))) h') 0
  have h₁ : (Models.origin univ (left P) (0 : ↥(left P).1ᗮ) &&
      Models.origin univ (right P) (0 : ↥(right P).1ᗮ)) = true := by
    simp [Models.origin]
  exact Bool.noConfusion ((h₁.symm.trans h₀ : true = false))

/-- An instance over `ℝ^∞`: `cofree ∧ cofree` is a non-initial spectrum over `ℝ^∞ × ℝ^∞`. -/
theorem realInfty_example :
    IsUniverse (WithLp 2 (Models.RealInfty × Models.RealInfty)) ∧
    Nontrivial ((CoordinateFree.externalSmashFunctor Models.RealInfty Models.RealInfty).obj
        (Models.cofreeSpectrum univ, Models.cofreeSpectrum univ) ⟶ Models.cofreeSpectrum univ) :=
  have := Models.isUniverse_realInfty
  ⟨inferInstance, cofree_smash_nontrivial⟩

/-! ### Pairings -/

section Pairing

open ExternalPairing

theorem left_level (V : (univ : IndexingSet U)) (W : (univ : IndexingSet U')) :
    V.1 = (left (prodMk V W)).1 :=
  (left_right_prodMk V W).1.symm

theorem right_level (V : (univ : IndexingSet U)) (W : (univ : IndexingSet U')) :
    W.1 = (right (prodMk V W)).1 :=
  (left_right_prodMk V W).2.symm

/-- A rectangle as a finite dimensional subspace. -/
abbrev ofRectangle (P : rectangles U U') : (univ : IndexingSet (WithLp 2 (U × U'))) :=
  ⟨P.1, (rectangles U U').finiteDimensional_of_mem _ P.2⟩

theorem level_left_right (P : rectangles U U') :
    (level (left P) (right P)).1 = (ofRectangle P).1 :=
  Submodule.ext fun z => (mem_rectangle_iff P z).symm

variable {X : Prespectrum.{u, u} (univ : IndexingSet U)}
  {Y : Prespectrum.{u, u} (univ : IndexingSet U')}
  {Z : Prespectrum.{u, u} (univ : IndexingSet (WithLp 2 (U × U')))}

/-- The pairing of a map out of the smash product prespectrum. -/
def pairingOfHom (φ : (Prespectrum.externalSmashFunctor U U').obj (X, Y) ⟶
    (Prespectrum.restrictIndexingSet (rectangles U U')).obj Z) : ExternalPairing X Y Z where
  map V W x y := φ.map (prodMk V W)
    (smashMk _ _ (move X (left_level V W) x) (move Y (right_level V W) y))
  continuous_comp V W S f g := (φ.map (prodMk V W)).continuous.comp <| continuous_smashMk_comp _ _
    ((continuous_move X (left_level V W)).comp f.continuous)
    ((continuous_move Y (right_level V W)).comp g.continuous)
  map_base_left _ _ _ := (congrArg (φ.map _) (smashMk_eq_base
    (Or.inl (X.structureMap_base _ _ _ _)))).trans (φ.map_base _)
  map_base_right _ _ _ := (congrArg (φ.map _) (smashMk_eq_base
    (Or.inr (Y.structureMap_base _ _ _ _)))).trans (φ.map_base _)
  map_structureMap V V' W W' h h' x y a b := by
    refine Eq.trans (congrArg (φ.map _) (congrArg₂ (smashMk _ _) ?_ ?_))
      (φ.map_structureMap (prodMk V W) (prodMk V' W') (level_mono h h') (smashMk _ _
        (move X (left_level V W) x) (move Y (right_level V W) y), OnePoint.some (point a b)))
    · exact move_structureMap X (left_level V W) (left_level V' W') h
        (left_mono (level_mono h h')) x a _ rfl
    · exact move_structureMap Y (right_level V W) (right_level V' W') h'
        (right_mono (level_mono h h')) y b _ rfl

/-- The map out of the smash product prespectrum of a pairing. -/
def homOfPairing (p : ExternalPairing X Y Z) : (Prespectrum.externalSmashFunctor U U').obj (X, Y) ⟶
    (Prespectrum.restrictIndexingSet (rectangles U U')).obj Z where
  map P := ⟨Quotient.lift (fun xy => move Z (level_left_right P)
      (p.map (left P) (right P) xy.1 xy.2)) (fun z z' hz => by
        have key : ∀ q : X.space (left P) × Y.space (right P),
            (q.1 = X.base _ ∨ q.2 = Y.base _) →
            move Z (level_left_right P) (p.map (left P) (right P) q.1 q.2) =
              Z.base (ofRectangle P) := by
          rintro ⟨x, y⟩ (rfl | rfl)
          · exact (congrArg (move Z _) (p.map_base_left _ _ _)).trans (Z.structureMap_base _ _ _ _)
          · exact (congrArg (move Z _) (p.map_base_right _ _ _)).trans (Z.structureMap_base _ _ _ _)
        rcases hz with rfl | ⟨hz, hz'⟩
        exacts [rfl, (key z hz).trans (key z' hz').symm]),
    (space_topology X Y P _).2 fun S f g =>
      (continuous_move Z (level_left_right P)).comp (p.continuous_comp _ _ S f g)⟩
  map_base P := (congrArg (move Z (level_left_right P)) (p.map_base_left _ _ _)).trans
    (Z.structureMap_base _ _ _ _)
  map_structureMap P P' h q := by
    obtain ⟨q, c⟩ := q
    induction q using Quotient.inductionOn with
    | h xy =>
      induction c using OnePoint.rec with
      | infty =>
        refine Eq.trans ?_ (Z.structureMap_infty _ _ _ _).symm
        refine (congrArg (move Z (level_left_right P')) ?_).trans (Z.structureMap_base _ _ _ _)
        exact (congrArg₂ (p.map _ _) (X.structureMap_infty _ _ _ _)
          (Y.structureMap_infty _ _ _ _)).trans (p.map_base_left _ _ _)
      | coe c =>
        exact (congrArg (move Z (level_left_right P'))
          (p.map_structureMap _ _ _ _ (left_mono h) (right_mono h) xy.1
          xy.2 ((complementProd P P').symm c).1 ((complementProd P P').symm c).2)).trans
            (move_structureMap Z (level_left_right P) (level_left_right P') _ h _ (point _ _) c rfl)

theorem pairingOfHom_homOfPairing (p : ExternalPairing X Y Z) :
    pairingOfHom (homOfPairing p) = p := by
  refine ExternalPairing.ext (funext fun V => funext fun W => funext fun x => funext fun y => ?_)
  show move Z (level_left_right (prodMk V W)) (p.map _ _ (move X (left_level V W) x)
    (move Y (right_level V W) y)) = _
  rw [p.map_move, move_move Z (level_congr (left_level V W) (right_level V W))]
  exact move_self Z _

theorem homOfPairing_pairingOfHom (φ : (Prespectrum.externalSmashFunctor U U').obj (X, Y) ⟶
    (Prespectrum.restrictIndexingSet (rectangles U U')).obj Z) :
    homOfPairing (pairingOfHom φ) = φ := by
  refine Prespectrum.Hom.ext (funext fun P => ContinuousMap.ext fun q => ?_)
  induction q using Quotient.inductionOn with
  | h xy =>
    refine Eq.trans ?_ ((φ.map_structureMap (prodMk (left P) (right P)) P (level_left_right P).le
      (smashMk _ _ (move X (left_level _ _) xy.1) (move Y (right_level _ _) xy.2),
        OnePoint.some 0)).symm.trans (congrArg (φ.map P) (congrArg₂ (smashMk _ _) ?_ ?_)))
    · rfl
    · exact (move_move X (left_level _ _) (left_level _ _).symm xy.1).trans (move_self X _)
    · exact (move_move Y (right_level _ _) (right_level _ _).symm xy.2).trans (move_self Y _)

end Pairing

section Laws

open ExternalPairing

variable (X : Spectrum.{u, u} (univ : IndexingSet U)) (Y : Spectrum.{u, u} (univ : IndexingSet U'))

/-- Maps out of `X ∧ Y` as pairings. -/
def pairingEquiv (Z : Spectrum.{u, u} (univ : IndexingSet (WithLp 2 (U × U')))) :
    (smashSpectrum X Y ⟶ Z) ≃
      ExternalPairing X.obj Y.obj Z.obj :=
  (homEquiv X Y Z).trans
    ⟨pairingOfHom, homOfPairing, homOfPairing_pairingOfHom, pairingOfHom_homOfPairing⟩

/-- The pairing `(x, y) ↦ x ∧ y` of `X` and `Y` with values in `X ∧ Y`. -/
def smashPairing :
    ExternalPairing X.obj Y.obj (smashSpectrum X Y).obj :=
  pairingEquiv X Y _ (𝟙 _)

variable {X Y} in
/-- The point `x ∧ y` of `X ∧ Y` at `V × W`. -/
abbrev smashPoint {V : (univ : IndexingSet U)} {W : (univ : IndexingSet U')} (x : X.obj.space V)
    (y : Y.obj.space W) : (smashSpectrum X Y).obj.space (level V W) :=
  (smashPairing X Y).map V W x y

theorem pairingEquiv_map {Z : Spectrum.{u, u} (univ : IndexingSet (WithLp 2 (U × U')))}
    (F : smashSpectrum X Y ⟶ Z) {V : (univ : IndexingSet U)}
    {W : (univ : IndexingSet U')} (x : X.obj.space V) (y : Y.obj.space W) :
    (pairingEquiv X Y Z F).map V W x y = F.hom.map (level V W) (smashPoint x y) := by
  let adj := (Spectrum.restrictIndexingSetEquivalence (rectangles U U')).symm.toAdjunction
  have h₁ := (congrArg (adj.homEquiv _ _) (Category.id_comp F)).symm.trans
    (adj.homEquiv_naturality_right (𝟙 _) F)
  have h₂ := (spectrificationAdjunction (rectangles U U')).homEquiv_naturality_right
    (adj.homEquiv _ _ (𝟙 (smashSpectrum X Y)))
    ((Spectrum.restrictIndexingSetEquivalence (rectangles U U')).functor.map F)
  exact congrArg (fun φ : (Prespectrum.externalSmashFunctor U U').obj (X.obj, Y.obj) ⟶
    (Prespectrum.restrictIndexingSet (rectangles U U')).obj Z.obj => (pairingOfHom φ).map V W x y)
      ((congrArg _ h₁).trans h₂)

/-- The universal property of the external smash product: each family of maps
`X V × Y W → Z (V × W)` that are based in each variable and compatible with the structure maps comes
from a unique map `X ∧ Y ⟶ Z`. -/
theorem isUniversal_smashPairing : (smashPairing X Y).IsUniversal := fun Z q => by
  refine ⟨(pairingEquiv X Y Z).symm q, fun V W x y => ?_, fun F hF => ?_⟩
  · rw [← pairingEquiv_map, Equiv.apply_symm_apply]
  · refine (pairingEquiv X Y Z).eq_symm_apply.2 (ExternalPairing.ext ?_)
    exact funext fun V => funext fun W => funext fun x => funext fun y =>
      (pairingEquiv_map X Y F x y).trans (hF V W x y)

/-- The external smash product is commutative: `X ∧ Y` is `Y ∧ X` pulled back along the isometry
`(v, w) ↦ (w, v)`, by `x ∧ y ↦ y ∧ x`. -/
theorem smash_comm : ∃ e : smashSpectrum X Y ≅ (Spectrum.pullback
      (LinearIsometryEquiv.withLpProdComm 2 ℝ U U').toLinearIsometry).obj (smashSpectrum Y X),
    ∀ V W (x : X.obj.space V) (y : Y.obj.space W), e.hom.hom.map (level V W) (smashPoint x y) =
      move (smashSpectrum Y X).obj (flip_level V W) (smashPoint y x) :=
  (isUniversal_smashPairing X Y).exists_comm (isUniversal_smashPairing Y X)

/-- The external smash product is associative: `(X ∧ Y) ∧ W` is `X ∧ (Y ∧ W)` pulled back along the
isometry `((u, v), w) ↦ (u, (v, w))`, by `(x ∧ y) ∧ w ↦ x ∧ (y ∧ w)`. -/
theorem smash_assoc {U'' : Type u} [NormedAddCommGroup U''] [InnerProductSpace ℝ U'']
    (W : Spectrum.{u, u} (univ : IndexingSet U'')) :
    ∃ e : smashSpectrum (smashSpectrum X Y) W ≅ (Spectrum.pullback
        (LinearIsometryEquiv.withLpProdAssoc 2 ℝ U U' U'').toLinearIsometry).obj
        (smashSpectrum X (smashSpectrum Y W)),
      ∀ V V' V'' (x : X.obj.space V) (y : Y.obj.space V') (w : W.obj.space V''),
        e.hom.hom.map _ (smashPoint (smashPoint x y) w) =
          move _ (assoc_level V V' V'') (smashPoint x (smashPoint y w)) :=
  (isUniversal_smashPairing X Y).exists_assoc (isUniversal_smashPairing Y W)
    (isUniversal_smashPairing _ W) (isUniversal_smashPairing X _)

end Laws

/-! ### The sphere spectrum -/

section Sphere

open ExternalPairing SpectrificationSanity

/-- The sphere spectrum. -/
abbrev sphereSpectrum (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] :
    Spectrum.{u, u} (univ : IndexingSet U) :=
  (spectrificationFunctor univ).obj (sphere U)

/-- The unit point of the sphere spectrum at a level: the origin of `S^V`. -/
def sphereUnit (V : (univ : IndexingSet U)) : (sphereSpectrum U).obj.space V :=
  ((spectrificationAdjunction univ).unit.app (sphere U)).map V (OnePoint.some 0)

/-- Maps out of the sphere spectrum are points at zero. -/
theorem represents_sphereUnit : Represents (sphereUnit (zeroLevel U)) :=
  fun Z => sphere_value Z

variable (U U') in
/-- The inclusion `w ↦ (0, w)`. -/
def inr : U' →ₗᵢ[ℝ] WithLp 2 (U × U') where
  toFun w := toLp 2 (0, w)
  map_add' _ _ := WithLp.ofLp_injective 2 (Prod.ext (add_zero 0).symm rfl)
  map_smul' c _ := WithLp.ofLp_injective 2 (Prod.ext (smul_zero c).symm rfl)
  norm_map' w := WithLp.norm_toLp_snd 2 U U' w

/-- The smash product with the sphere spectrum `S` over `U` extends spectra from `U'` to `U × U'`: a
map from `Y` to the restriction of `Z` is `y ↦ F (1 ∧ y)` for a unique `F : S ∧ Y ⟶ Z`. -/
theorem sphere_smash (Y : Spectrum.{u, u} (univ : IndexingSet U'))
    (Z : Spectrum.{u, u} (univ : IndexingSet (WithLp 2 (U × U'))))
    (f : Y ⟶ (Spectrum.pullback (inr U U')).obj Z) :
    ∃! F : smashSpectrum (sphereSpectrum U) Y ⟶ Z, ∀ W (y : Y.obj.space W),
      F.hom.map _ (smashPoint (sphereUnit (zeroLevel U)) y) =
        move Z.obj (unit_level (fun _ => rfl) W) (f.hom.map W y) :=
  (isUniversal_smashPairing _ Y).existsUnique_unit represents_sphereUnit (fun _ => rfl) f

/-- The sphere spectrum over the zero space is a unit: `S ∧ Y` is `Y` for a spectrum `Y` of
compactly generated spaces, by `1 ∧ y ↦ y`. -/
theorem sphere_smash_of_unique [Unique U] (Y : Spectrum.{u, u} (univ : IndexingSet U'))
    [∀ W, UCompactlyGeneratedSpace.{u} (Y.obj.space W)] :
    ∃ e : smashSpectrum (sphereSpectrum U) Y ≅
        (Spectrum.pullback (LinearIsometryEquiv.withLpUniqueProd 2 ℝ U U').toLinearIsometry).obj Y,
      ∀ W (y : Y.obj.space W), e.hom.hom.map _ (smashPoint (sphereUnit (zeroLevel U)) y) =
        move Y.obj (snd_level (g := inr U U') (fun _ => rfl) (fun _ => rfl) W) y :=
  (isUniversal_smashPairing _ Y).exists_unit (g := inr U U') represents_sphereUnit (fun _ => rfl)
    (fun _ => rfl) fun _ => WithLp.ofLp_injective 2 (Prod.ext (Subsingleton.elim _ _) rfl)

/-- The smash product of two sphere spectra is the sphere spectrum of the orthogonal sum: maps out
of `S ∧ S'` into a spectrum `Z` are the points of `Z` at zero, by evaluation at the pair of units.
The spheres are compact Hausdorff, so this is an instance in compactly generated spaces. -/
theorem externalSmash_sphere_value
    (Z : Spectrum.{u, u} (univ : IndexingSet (WithLp 2 (U × U')))) :
    Function.Bijective fun F : smashSpectrum (sphereSpectrum U) (sphereSpectrum U') ⟶ Z =>
      F.hom.map _ (smashPoint (sphereUnit (zeroLevel U)) (sphereUnit (zeroLevel U'))) := by
  let p := smashPairing (sphereSpectrum U) (sphereSpectrum U')
  refine ⟨fun F G h => ?_, fun z => ?_⟩
  · refine hom_ext_unit (isUniversal_smashPairing _ _) represents_sphereUnit ?_
    refine represents_sphereUnit.induction
      (fun W y => (p.comp F.hom).map _ W _ y = (p.comp G.hom).map _ W _ y) h (fun W => ?_)
      (fun _ _ h y b hy => eq_push_right _ _ h y b _ hy)
      fun _ _ h y hy => eq_lift_right _ _ h y _ hy
    rw [map_base_right, map_base_right]
  · obtain ⟨f, hf⟩ := (represents_sphereUnit ((Spectrum.pullback (inr U U')).obj Z)).surjective
      (move Z.obj (unit_level (fun _ => rfl) (zeroLevel U')).symm z)
    obtain ⟨F, hF, -⟩ := sphere_smash _ Z f
    exact ⟨F, (hF _ _).trans ((congrArg (move Z.obj _) hf).trans
      ((move_move Z.obj _ _ z).trans (move_self Z.obj z)))⟩

end Sphere

end CoordinateFree.ExternalSmashSanity

end

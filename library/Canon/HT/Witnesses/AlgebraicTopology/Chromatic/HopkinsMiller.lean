import Canon.AlgebraicTopology.Chromatic.HopkinsMiller
import Canon.AlgebraicTopology.Chromatic.HopkinsMiller.Sanity
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open CategoryTheory Limits AlgebraicTopology CosimplicialObject
open scoped Simplicial

namespace HT.Witnesses.AlgebraicTopology.Chromatic.HopkinsMiller

universe w u

section HomotopyGroupFunctor

variable {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The generalized loop `f ∘ γ` of a based map `f : (X, x) → (Y, y)`. -/
def genLoopMap (f : C(X, Y)) {x : X} {y : Y} (hf : f x = y) (γ : GenLoop N X x) :
    GenLoop N Y y :=
  ⟨f.comp γ.1, fun t ht ↦ by rw [ContinuousMap.comp_apply, γ.2 t ht, hf]⟩

/-- Composition with `f` commutes with concatenation along the `i`-th coordinate. -/
theorem genLoopMap_transAt [DecidableEq N] (f : C(X, Y)) {x : X} {y : Y} (hf : f x = y) (i : N)
    (p q : GenLoop N X x) :
    genLoopMap f hf (GenLoop.transAt i p q) =
      GenLoop.transAt i (genLoopMap f hf p) (genLoopMap f hf q) := by
  refine GenLoop.ext _ _ fun t ↦ ?_
  change f (GenLoop.transAt i p q t) = GenLoop.transAt i (genLoopMap f hf p) (genLoopMap f hf q) t
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

/-- The map `π_N(X, x) → π_N(Y, y)`, `[γ] ↦ [f ∘ γ]`, of a based map. -/
def homotopyGroupMap (f : C(X, Y)) {x : X} {y : Y} (hf : f x = y) :
    HomotopyGroup N X x → HomotopyGroup N Y y :=
  Quotient.lift (fun p ↦ (⟦genLoopMap f hf p⟧ : HomotopyGroup N Y y))
    fun _ _ h ↦ Quotient.sound (ContinuousMap.HomotopicRel.comp_continuousMap h f)

/-- `[γ] ↦ [f ∘ γ]` is a group homomorphism. -/
def homotopyGroupHom [DecidableEq N] [Nonempty N] (f : C(X, Y)) {x : X} {y : Y}
    (hf : f x = y) : HomotopyGroup N X x →* HomotopyGroup N Y y :=
  MonoidHom.mk' (homotopyGroupMap f hf) fun a b ↦ Quotient.inductionOn₂ a b fun p q ↦ by
    have h1 : ((· * ·) : _ → _ → HomotopyGroup N X x) ⟦p⟧ ⟦q⟧ =
        ⟦GenLoop.transAt (Classical.arbitrary N) q p⟧ := HomotopyGroup.mul_spec
    have h2 : ((· * ·) : _ → _ → HomotopyGroup N Y y) ⟦genLoopMap f hf p⟧ ⟦genLoopMap f hf q⟧ =
        ⟦GenLoop.transAt (Classical.arbitrary N) (genLoopMap f hf q) (genLoopMap f hf p)⟧ :=
      HomotopyGroup.mul_spec
    refine (congrArg (homotopyGroupMap f hf) h1).trans (Eq.trans ?_ h2.symm)
    exact congrArg (fun l ↦ (⟦l⟧ : HomotopyGroup N Y y))
      (genLoopMap_transAt f hf (Classical.arbitrary N) q p)

/-- A based map preserves the base point. -/
theorem pt_map {A B : PointedTopCat.{u}} (f : A ⟶ B) : f.right.hom A.pt = B.pt :=
  congrArg (fun g : TopCat.of PUnit.{u + 1} ⟶ B.right ↦ g.hom PUnit.unit) (Under.w f)

/-- The functor `π_{n+2}` on based spaces, valued in abelian groups. -/
def piFunctor (n : ℕ) : PointedTopCat.{u} ⥤ AddCommGrpCat.{u} where
  obj A := AddCommGrpCat.of (Additive (HomotopyGroup (Fin (n + 2)) A.right A.pt))
  map f := AddCommGrpCat.ofHom (MonoidHom.toAdditive (homotopyGroupHom f.right.hom (pt_map f)))
  map_id A := AddCommGrpCat.ext fun a ↦ by
    induction a using Additive.rec with | _ q
    induction q using Quotient.inductionOn with | _ p
    exact congrArg (fun l ↦ Additive.ofMul (⟦l⟧ : HomotopyGroup (Fin (n + 2)) A.right A.pt))
      (GenLoop.ext _ _ fun _ ↦ rfl)
  map_comp {A _ C} f g := AddCommGrpCat.ext fun a ↦ by
    induction a using Additive.rec with | _ q
    induction q using Quotient.inductionOn with | _ p
    exact congrArg (fun l ↦ Additive.ofMul (⟦l⟧ : HomotopyGroup (Fin (n + 2)) C.right C.pt))
      (GenLoop.ext _ _ fun _ ↦ rfl)

/-- The homotopy group functor `π_{n+2}`: an instance of `PointedTopCat.HomotopyGroupFunctor n`. -/
def homotopyGroupFunctor (n : ℕ) : PointedTopCat.HomotopyGroupFunctor.{u} n where
  functor := piFunctor n
  equiv _ := AddEquiv.refl _
  equiv_map _ _ := rfl

end HomotopyGroupFunctor

section General

variable (Z : CosimplicialObject (ℤ → AddCommGrpCat.{w}))

/-- The cosimplicial abelian group `Z(t)`, the degree-`t` part of `Z`. -/
abbrev row (t : ℤ) : CosimplicialObject AddCommGrpCat.{w} :=
  ((CosimplicialObject.whiskering _ _).obj (Pi.eval (fun _ : ℤ ↦ AddCommGrpCat.{w}) t)).obj Z

/-- The alternating coface complex of `Z(t)`, extended by zero to `ℤ`. -/
abbrev rowComplex (t : ℤ) : CochainComplex AddCommGrpCat.{w} ℤ :=
  ((alternatingCofaceMapComplex AddCommGrpCat.{w}).obj (row Z t)).extend
    ComplexShape.embeddingUpNat

/-- The `E₁`-page: `E₁^{p,q}` is the `p`-th term of the complex of `Z(-q)`; `d₁` runs along rows. -/
def page1 : HomologicalComplex AddCommGrpCat.{w} (ComplexShape.up' (⟨1, 1 - 1⟩ : ℤ × ℤ)) where
  X pq := (rowComplex Z (-pq.2)).X pq.1
  d pq pq' := if h : pq.2 = pq'.2 then
      (rowComplex Z (-pq.2)).d pq.1 pq'.1 ≫ eqToHom (by rw [h]) else 0
  shape pq pq' h := by
    split_ifs with hq
    · rw [(rowComplex Z (-pq.2)).shape pq.1 pq'.1 fun h' => h ?_, zero_comp]
      change pq + ((1 : ℤ), (1 : ℤ) - 1) = pq'
      change pq.1 + 1 = pq'.1 at h'
      exact Prod.ext (by simpa using h') (by simpa using hq)
    · rfl
  d_comp_d' pq pq' pq'' _ _ := by
    obtain ⟨p, q⟩ := pq
    obtain ⟨p', q'⟩ := pq'
    obtain ⟨p'', q''⟩ := pq''
    dsimp only
    split_ifs with h₁ h₂
    · subst h₁ h₂
      simp
    · simp
    · simp
    · simp

/-- A page with zero differentials and objects the homology of `page1`. -/
def zeroDiff (r : ℤ) :
    HomologicalComplex AddCommGrpCat.{w} (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) where
  X pq := (page1 Z).homology pq
  d _ _ := 0

/-- The homology of `zeroDiff r` is its objects. -/
def zeroDiffHomologyIso (r : ℤ) (pq : ℤ × ℤ) :
    (zeroDiff Z r).homology pq ≅ (page1 Z).homology pq :=
  ((zeroDiff Z r).isoHomologyπ _ pq rfl rfl).symm ≪≫ (zeroDiff Z r).iCyclesIso pq _ rfl rfl

/-- The pages: `page1`, then `H(E₁)` with zero differentials from page `2` on. -/
def pages (r : ℤ) :
    HomologicalComplex AddCommGrpCat.{w} (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) :=
  if h : r = 1 then cast (by rw [h]) (page1 Z) else zeroDiff Z r

/-- From page `2` on, the pages are `zeroDiff`. -/
theorem pages_of_ne {r : ℤ} (h : r ≠ 1) : pages Z r = zeroDiff Z r := dif_neg h

/-- `H(Eᵣ) ≅ H(E₁)` for every `r`. -/
def pagesHomologyIso (r : ℤ) (pq : ℤ × ℤ) : (pages Z r).homology pq ≅ (page1 Z).homology pq :=
  if h : r = 1 then eqToIso (by subst h; rfl)
  else eqToIso (by rw [pages_of_ne Z h]) ≪≫ zeroDiffHomologyIso Z r pq

/-- The spectral sequence: `E₁ = page1`, `Eᵣ = H(E₁)` with zero differentials for `r ≥ 2`. -/
def spectralSequence : CohomologicalSpectralSequence AddCommGrpCat.{w} 1 where
  page r _ := pages Z r
  iso r r' pq hrr' _ := pagesHomologyIso Z r pq ≪≫ eqToIso (by rw [pages_of_ne Z (by omega)]; rfl)

/-- `E₁^{s,t}`, the `s`-th term of the complex of `Z(a)` at `a = t`, is `Z^s(t)`. -/
def e₁IsoAux (s : ℕ) {a t : ℤ} (h : a = t) : (rowComplex Z a).X s ≅ (Z.obj ⦋s⦌) t :=
  ((alternatingCofaceMapComplex AddCommGrpCat.{w}).obj (row Z a)).extendXIso
    ComplexShape.embeddingUpNat rfl ≪≫ eqToIso (by subst h; rfl)

/-- The differential of the complex of `Z(a)`, `a = t`, is the alternating coface sum of `Z(t)`. -/
theorem rowComplex_d (s : ℕ) {a t : ℤ} (h : a = t) :
    (rowComplex Z a).d s (s + 1 : ℕ) = (e₁IsoAux Z s h).hom ≫
      AlternatingCofaceMapComplex.objD (row Z t) s ≫ (e₁IsoAux Z (s + 1) h).inv := by
  subst h
  simp only [e₁IsoAux]
  refine ((alternatingCofaceMapComplex AddCommGrpCat.{w}).obj (row Z a)).extend_d_eq
    ComplexShape.embeddingUpNat (i := s) (j := s + 1) rfl rfl |>.trans ?_
  exact congrArg (fun f => _ ≫ f ≫ _) (CochainComplex.of_d (fun n => (row Z a).obj ⦋n⦌)
    (AlternatingCofaceMapComplex.objD (row Z a)) s)

/-- A spectral sequence with the `E₁`-page of a cosimplicial object `Y` for functors `π_t`:
`E₁^{s,t} = π_t Yˢ`, zero for `s < 0`, `d₁` the alternating coface sum (helper, local to this
file). -/
structure BousfieldKanSpectralSequence {D : Type*} [Category D]
    (π : ℤ → D ⥤ AddCommGrpCat.{w}) (Y : CosimplicialObject D) where
  /-- The spectral sequence. -/
  E : CohomologicalSpectralSequence AddCommGrpCat.{w} 1
  /-- `E₁^{s,t} ≅ π_t Yˢ`. -/
  e₁Iso (s : ℕ) (t : ℤ) : (E.page 1 le_rfl).X ((s : ℤ), -t) ≅ (π t).obj (Y.obj ⦋s⦌)
  /-- The first page vanishes in negative cosimplicial degree. -/
  isZero (p q : ℤ) (hp : p < 0) : IsZero ((E.page 1 le_rfl).X (p, q))
  /-- `d₁` is the alternating coface sum. -/
  d₁ (s : ℕ) (t : ℤ) : (E.page 1 le_rfl).d ((s : ℤ), -t) (((s + 1 : ℕ) : ℤ), -t) =
    (e₁Iso s t).hom ≫ AlternatingCofaceMapComplex.objD (Y ⋙ π t) s ≫ (e₁Iso (s + 1) t).inv

/-- The Bousfield–Kan spectral sequence of a cosimplicial graded abelian group `Z`:
`E₁^{s,t} = Z^s(t)`, `d₁` the alternating coface sum, `E_r = H(E₁)` for `r ≥ 2`. -/
def bk : BousfieldKanSpectralSequence (fun t ↦ Pi.eval (fun _ : ℤ ↦ AddCommGrpCat.{w}) t) Z where
  E := spectralSequence Z
  e₁Iso s t := e₁IsoAux Z s (neg_neg t)
  isZero p q hp := ((alternatingCofaceMapComplex AddCommGrpCat.{w}).obj
    (row Z (-q))).isZero_extend_X _ p fun i h => by
      simp only [ComplexShape.embeddingUpNat_f] at h
      omega
  d₁ s t := by
    change (if h : -t = -t then (rowComplex Z (-(-t))).d s (s + 1 : ℕ) ≫ eqToHom _ else 0) = _
    rw [dif_pos rfl, eqToHom_refl, Category.comp_id]
    exact rowComplex_d Z s (neg_neg t)

end General

section Strict

variable (πF : (n : ℕ) → PointedTopCat.HomotopyGroupFunctor.{u} n)
  (Y : CosimplicialObject TopCat.{u}) (pt : (n : ℕ) → Y.obj ⦋n⦌)
  (hpt : ∀ {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌), (Y.map g).hom (pt m) = pt n)

/-- The cosimplicial based space `[k] ↦ (Yᵏ, yᵏ)` of strictly compatible base points. -/
def pointed : CosimplicialObject PointedTopCat.{u} where
  obj k := PointedTopCat.of (Y.obj k) (pt k.len)
  map {k l} g := Under.homMk (Y.map g) (by ext; exact hpt (m := k.len) (n := l.len) g)
  map_id k := Under.UnderMorphism.ext (Y.map_id k)
  map_comp f g := Under.UnderMorphism.ext (Y.map_comp f g)

/-- `π_t` on based spaces: `π_{n+2}` for `t = n + 2`, zero for `t ≤ 1` (rows not pinned). -/
def piGraded (t : ℤ) : PointedTopCat.{u} ⥤ AddCommGrpCat.{u} :=
  match t with
  | Int.ofNat (n + 2) => (πF n).functor
  | _ => (Functor.const _).obj (AddCommGrpCat.of PUnit)

/-- The coefficient system `[k] ↦ (t ↦ π_t(Yᵏ, yᵏ))`. -/
def coeffOf : CosimplicialObject (ℤ → AddCommGrpCat.{u}) :=
  pointed Y pt hpt ⋙ Functor.pi' (piGraded πF)

/-- The class `σ = [y⁰] ∈ Ker(π₀Y⁰ ⇉ π₀Y¹)`. -/
def sigmaOf : Y.pi0Equalizer :=
  ⟨ZerothHomotopy.mk (pt 0), fun x hx ↦ by
    rw [HopkinsMillerSanity.mk_map_eq (Y.δ (n := 0) 0) hx,
      HopkinsMillerSanity.mk_map_eq (Y.δ (n := 0) 1) hx]
    exact congrArg ZerothHomotopy.mk
      ((hpt (SimplexCategory.δ (0 : Fin 2))).trans (hpt (SimplexCategory.δ (1 : Fin 2))).symm)⟩

end Strict

section Model

/-- The cosimplicial path space `[n] ↦ Z^{Hom([n],[1])}` of a space `Z` (its `Tot` is the path
space `Z^{Δ¹}`); the operator of `g : [m] → [n]` is precomposition `x ↦ (h ↦ x (g ≫ h))`. -/
def pathSpace (Z : Type) [TopologicalSpace Z] : CosimplicialObject TopCat.{0} where
  obj k := TopCat.of ((k ⟶ ⦋1⦌) → Z)
  map g := TopCat.ofHom ⟨fun x h ↦ x (g ≫ h), continuous_pi fun _ ↦ continuous_apply _⟩
  map_id _ := TopCat.ext fun x ↦ funext fun h ↦ congrArg x (Category.id_comp h)
  map_comp f g := TopCat.ext fun x ↦ funext fun h ↦ congrArg x (Category.assoc f g h)

/-- The 2-sphere `S² ⊆ ℝ³`. -/
abbrev sphere2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The north pole `(0, 0, 1)` of `S²`. -/
def northPole : sphere2 :=
  ⟨EuclideanSpace.single 2 1, by simp⟩

/-- The base point of `Yⁿ = (S²)^{Hom([n],[1])}`: the constant map at the north pole. -/
def constPole (n : ℕ) : (pathSpace sphere2).obj ⦋n⦌ :=
  fun _ ↦ northPole

end Model

section BKOf

variable {D : Type*} [Category D] (π : ℤ → D ⥤ AddCommGrpCat.{w}) (Y : CosimplicialObject D)

/-- The Bousfield–Kan spectral sequence of a cosimplicial object `Y` for functors `π_t`: the
spectral sequence `bk` of the cosimplicial graded abelian group `[s] ↦ (t ↦ π_t Yˢ)`. -/
def bkOf : BousfieldKanSpectralSequence π Y where
  E := (bk (Y ⋙ Functor.pi' π)).E
  e₁Iso := (bk (Y ⋙ Functor.pi' π)).e₁Iso
  isZero := (bk (Y ⋙ Functor.pi' π)).isZero
  d₁ := (bk (Y ⋙ Functor.pi' π)).d₁

end BKOf

section FreeMonad

open CoordinateFree

/-- A free algebra on `X` for a `Σ`-object `C` over `L`, by its universal property among
`Σₙ`-invariant families of maps out of `C[n] ⋉ X^(n)` (helper, local to this file). -/
structure FreeAlgebra.{u₁, v₁, w₁} {U : Type u₁} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (C : SigmaObjectOverL.{u₁, w₁} U)
    (X : Spectrum.{u₁, v₁} (IndexingSet.univ : IndexingSet U)) where
  /-- The underlying spectrum. -/
  spectrum : Spectrum.{u₁, v₁} (IndexingSet.univ : IndexingSet U)
  /-- The summand inclusions. -/
  unit (n : ℕ) : TwistedSmashPowerHom (C.aug n) X.obj spectrum.obj
  unit_isInvariant (n : ℕ) : (unit n).IsInvariant
  universal (Y : Spectrum.{u₁, v₁} (IndexingSet.univ : IndexingSet U))
    (g : ∀ n : ℕ, TwistedSmashPowerHom (C.aug n) X.obj Y.obj)
    (hg : ∀ n, (g n).IsInvariant) :
    ∃! φ : spectrum ⟶ Y, ∀ (n : ℕ) t V W h x,
      φ.hom.map W (((unit n).hom t).map V W h x) = ((g n).hom t).map V W h x

/-- A monad on spectra whose values are the free algebras of `C`, with the unit given by a point
of `C[1]`. This is a helper local to this file; it does not ask for an operad structure on `C`,
so it is weaker than `ComplementaryLemmas.OperadMonad`. -/
structure FreeAlgebraMonad.{u₁, v₁, w₁} {U : Type u₁} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] (C : SigmaObjectOverL.{u₁, w₁} U) where
  /-- The monad. -/
  toMonad : CategoryTheory.Monad (Spectrum.{u₁, v₁} (IndexingSet.univ : IndexingSet U))
  /-- The free algebras. -/
  free (X : Spectrum.{u₁, v₁} (IndexingSet.univ : IndexingSet U)) : FreeAlgebra C X
  /-- The values of the monad are the free algebras. -/
  iso (X : Spectrum.{u₁, v₁} (IndexingSet.univ : IndexingSet U)) :
    toMonad.obj X ≅ (free X).spectrum
  map_unit {X Y : Spectrum.{u₁, v₁} (IndexingSet.univ : IndexingSet U)} (f : X ⟶ Y) (n : ℕ) :
    ∀ c (V : Fin n → (IndexingSet.univ : IndexingSet U)) W h (x : ∀ i, X.obj.space (V i)),
      (toMonad.map f).hom.map W ((iso X).inv.hom.map W ((((free X).unit n).hom c).map V W h x)) =
        (iso Y).inv.hom.map W
          ((((free Y).unit n).hom c).map V W h fun i => f.hom.map (V i) (x i))
  exists_one : ∃ c, ∀ (X : Spectrum.{u₁, v₁} (IndexingSet.univ : IndexingSet U))
    (V : (IndexingSet.univ : IndexingSet U)) h (x : X.obj.space V),
      (toMonad.η.app X).hom.map V x =
        (iso X).inv.hom.map V ((((free X).unit 1).hom c).map (fun _ => V) V h fun _ => x)

/-- A cotriple resolution of an algebra `X`: an augmented simplicial algebra identified with the
bar construction of the free–forgetful comonad (helper, local to this file). -/
structure FreeAlgebraMonad.CotripleResolution.{u₁, v₁, w₁} {U : Type u₁} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {C : SigmaObjectOverL.{u₁, w₁} U}
    (T : FreeAlgebraMonad.{u₁, v₁, w₁} C) (X : T.toMonad.Algebra) where
  /-- The augmented simplicial algebra. -/
  toAugmented : SimplicialObject.Augmented T.toMonad.Algebra
  /-- Its levels. -/
  iso (n : ℕ) : toAugmented.left.obj (Opposite.op ⦋n⦌) ≅
    T.toMonad.adj.toComonad.barObj X (n + 1)
  /-- Its augmentation object. -/
  isoRight : toAugmented.right ≅ X
  δ_eq (n : ℕ) (i : Fin (n + 2)) : SimplicialObject.δ toAugmented.left i =
    (iso (n + 1)).hom ≫ T.toMonad.adj.toComonad.barFace X (n + 1) i ≫ (iso n).inv
  σ_eq (n : ℕ) (i : Fin (n + 1)) : SimplicialObject.σ toAugmented.left i =
    (iso n).hom ≫ T.toMonad.adj.toComonad.barDegeneracy X n i ≫ (iso (n + 1)).inv
  hom_eq : toAugmented.hom.app (Opposite.op ⦋0⦌) =
    (iso 0).hom ≫ T.toMonad.adj.toComonad.barFace X 0 0 ≫ isoRight.inv

end FreeMonad

section UnitOperad

open CoordinateFree OnePoint

universe v

variable (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "ℒ(" n ")" => LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

/-- `f·1 = f` on `L[n]`. -/
theorem permRight_one {n : ℕ} (f : ℒ(n)) : f.permRight 1 = f := by
  obtain ⟨f⟩ := f
  simp only [LinearIsometrySpace.permRight, LinearIsometrySpace.mk.injEq]
  ext x
  rfl

/-- The identification `U¹ ≅ U`, `x ↦ x₀`, as a point of `L[1]`. -/
def iota : ℒ(1) := ⟨{
    toLinearMap := (LinearMap.proj 0).comp (WithLp.linearEquiv 2 ℝ (Fin 1 → U)).toLinearMap
    norm_map' := fun x => by
      rw [PiLp.norm_eq_of_L2 x, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
      rfl }⟩

/-- `iota(V₀) = V₀`. -/
theorem iota_level (V : Fin 1 → 𝕌) : (IndexingSet.imageLevel (iota U) V).1 = (V 0).1 := by
  ext y
  simp only [IndexingSet.piLevel, Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact (z 0).2
  · intro hy
    exact ⟨_, ⟨fun i => ⟨y, Subsingleton.elim 0 i ▸ hy⟩, rfl⟩, rfl⟩

/-- The operations of the unit operad: one operation in arity `1`, none otherwise. -/
def unitOps (n : ℕ) : Type :=
  match n with
  | 1 => Unit
  | _ => Empty

instance (n : ℕ) : TopologicalSpace (unitOps n) := ⊥

instance (n : ℕ) : DiscreteTopology (unitOps n) := ⟨rfl⟩

instance : IsEmpty (unitOps 0) := inferInstanceAs (IsEmpty Empty)

instance (n : ℕ) : IsEmpty (unitOps (n + 2)) := inferInstanceAs (IsEmpty Empty)

/-- The augmentation of the unit operad: `1 ↦ iota`. -/
def unitAug (n : ℕ) (c : unitOps n) : ℒ(n) :=
  match n, c with
  | 1, _ => iota U
  | 0, e => isEmptyElim e
  | _ + 2, e => isEmptyElim e

/-- The unit operad `I` over `L`: `I[1] = {1}` over `U¹ ≅ U`, `I[n] = ∅` for `n ≠ 1`. -/
def unitSigma : SigmaObjectOverL.{u, 0} U where
  ops := unitOps
  act c _ := c
  act_one _ := rfl
  act_mul _ _ _ := rfl
  continuous_act _ := continuous_id
  aug n := ⟨unitAug U n, continuous_bot⟩
  aug_act {n} c σ := by
    match n, c with
    | 1, c =>
      obtain rfl := Subsingleton.elim σ 1
      exact (permRight_one U _).symm
    | 0, e => exact isEmptyElim e
    | _ + 2, e => exact isEmptyElim e

instance : IsEmpty ((unitSigma U).ops 0) := inferInstanceAs (IsEmpty Empty)

instance (n : ℕ) : IsEmpty ((unitSigma U).ops (n + 2)) := inferInstanceAs (IsEmpty Empty)

/-- The operation `1 ∈ I[1]` lies over `iota`. -/
theorem unit_level (t : (unitSigma U).ops 1) (V : Fin 1 → 𝕌) :
    (IndexingSet.imageLevel ((unitSigma U).aug 1 t) V).1 = (V 0).1 :=
  iota_level U V

variable {U}

/-- The unique map `∅ ⋉ X^(n) → Y`. -/
def twistedOfIsEmpty {T : Type*} [TopologicalSpace T] [IsEmpty T] {n : ℕ} (ξ : C(T, ℒ(n)))
    (X Y : Prespectrum.{u, v} 𝕌) : TwistedSmashPowerHom ξ X Y where
  hom t := isEmptyElim t
  continuous_thom _ _ _ _ _ := continuous_const.congr fun q => by
    obtain ⟨q, x⟩ := q
    induction q using OnePoint.rec with
    | infty => rfl
    | coe q => exact isEmptyElim q.1.1

/-- The identity multimap `X^(1) → iota*X`, `x at V ↦ i(x₀, 0)` at `W = V₀`. -/
def idSmash (X : Prespectrum.{u, v} 𝕌) : SmashPowerMap (iota U) X X where
  map V W h := (X.structureMap (V 0) W (h.trans (iota_level U V)).ge).comp
    ⟨fun x => (x 0, OnePoint.some 0), (continuous_apply 0).prodMk continuous_const⟩
  map_base V W h x i hx := by
    obtain rfl := Subsingleton.elim i 0
    change X.structureMap (V 0) W _ (x 0, OnePoint.some 0) = _
    rw [hx]
    exact X.structureMap_base _ _ _ _
  map_structureMap V V' hV W W' h h' hW x a b hb := by
    change X.structureMap (V' 0) W' _ (X.structureMap (V 0) (V' 0) (hV 0)
        (x 0, OnePoint.some (a 0)), OnePoint.some 0) =
      X.structureMap W W' hW (X.structureMap (V 0) W _ (x 0, OnePoint.some 0),
        OnePoint.some b)
    rw [X.structureMap_trans, X.structureMap_trans]
    congr 3
    refine Subtype.ext ?_
    change (a 0 : U) + 0 = 0 + (b : U)
    rw [add_zero, zero_add]
    exact hb.symm

/-- The Thom-space piece `{(1, w) : w ⊥ iota(⊕V)}` over a compact `K ∋ 1` is `W - V₀`. -/
def thomPiece (K : Set (unitOps 1)) (hK : () ∈ K) (V : Fin 1 → 𝕌) (W : 𝕌) :
    {p : unitOps 1 × W.1 // p.1 ∈ K ∧
      (p.2 : U) ∈ (IndexingSet.imageLevel (unitAug U 1 p.1) V).1ᗮ} ≃ₜ ↥(W.1 ⊓ (V 0).1ᗮ) where
  toFun p := ⟨p.1.2, p.1.2.2, unit_level U () V ▸ p.2.2⟩
  invFun y := ⟨((), ⟨y, y.2.1⟩), hK, (unit_level U () V).symm ▸ y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (continuous_const.prodMk (continuous_subtype_val.subtype_mk _)).subtype_mk _

/-- The unit `η : I[1] ⋉ X^(1) → X`: the identity multimap at the operation `1`. -/
def unitHom (X : Prespectrum.{u, v} 𝕌) : TwistedSmashPowerHom ((unitSigma U).aug 1) X X where
  hom _ := idSmash X
  continuous_thom K _ V W hK := by
    by_cases hK1 : () ∈ K
    · have hle : (V 0).1 ≤ W.1 := unit_level U () V ▸ hK () hK1
      refine ((X.structureMap (V 0) W hle).continuous.comp
        (((continuous_apply 0).comp continuous_snd).prodMk
          ((thomPiece K hK1 V W).onePointCongr.continuous.comp continuous_fst))).congr ?_
      rintro ⟨q, x⟩
      induction q using OnePoint.rec with
      | infty => exact X.structureMap_infty _ _ _ _
      | coe p =>
        change X.structureMap (V 0) W hle (x 0, OnePoint.some _) =
          X.structureMap _ W _ (X.structureMap (V 0) _ _ (x 0, OnePoint.some 0),
            OnePoint.some _)
        rw [X.structureMap_trans]
        congr 3
        exact Subtype.ext (zero_add _).symm
    · refine (continuous_const (y := X.base W)).congr fun q => ?_
      obtain ⟨q, x⟩ := q
      induction q using OnePoint.rec with
      | infty => rfl
      | coe p => exact absurd p.2.1 hK1

/-- A statement about level families `V : Fin 1 → 𝕌` and points `x` of `∏ X_{Vᵢ}` holds once it
holds on the constant families `V = (v)`, `x = (y)`. -/
theorem fin_one_cases {X : Prespectrum.{u, v} 𝕌}
    (P : ∀ V : Fin 1 → 𝕌, (∀ i, X.space (V i)) → Prop)
    (hP : ∀ v (y : X.space v), P (fun _ => v) fun _ => y) V x : P V x := by
  suffices ∀ v V (hV : (fun _ : Fin 1 => v) = V) x, P V x from this _ V (funext fun i => by
    rw [Subsingleton.elim i 0]) x
  intro v V hV x
  subst hV
  convert hP v (x 0) using 1
  funext i
  rw [Subsingleton.elim i 0]

variable {X Y : Spectrum.{u, v} 𝕌}

/-- The map `X → Y` of a map `I[1] ⋉ X^(1) → Y`: its multimap at the operation `1` on
`V = (W)`, at level `W`. -/
def desc (g : TwistedSmashPowerHom ((unitSigma U).aug 1) X.obj Y.obj) : X ⟶ Y :=
  ObjectProperty.homMk
    { map := fun W => ((g.hom ()).map (fun _ => W) W (unit_level U () fun _ => W).symm).comp
        ⟨fun x _ => x, continuous_pi fun _ => continuous_id⟩
      map_base := fun W => (g.hom ()).map_base _ W _ _ 0 rfl
      map_structureMap := fun V W h p => by
        obtain ⟨x, a⟩ := p
        induction a using OnePoint.rec with
        | infty =>
          rw [X.obj.structureMap_infty, Y.obj.structureMap_infty]
          exact (g.hom ()).map_base _ W _ _ 0 rfl
        | coe a =>
          exact (g.hom ()).map_structureMap (fun _ => V) (fun _ => W) (fun _ => h) V W
            (unit_level U () fun _ => V).symm (unit_level U () fun _ => W).symm h (fun _ => x)
            (fun _ => a) a rfl }

/-- `desc g ∘ η = g`. -/
theorem desc_spec (g : TwistedSmashPowerHom ((unitSigma U).aug 1) X.obj Y.obj) (t : unitOps 1)
    (V : Fin 1 → 𝕌) (W : 𝕌) (h : W.1 = (IndexingSet.imageLevel ((unitSigma U).aug 1 t) V).1)
    (x : ∀ i, X.obj.space (V i)) :
    (desc g).hom.map W (((unitHom X.obj).hom t).map V W h x) = (g.hom t).map V W h x := by
  cases t
  revert W
  refine fin_one_cases (fun V x => ∀ W h, (desc g).hom.map W
    (((unitHom X.obj).hom ()).map V W h x) = (g.hom ()).map V W h x) ?_ V x
  intro v y W h
  obtain rfl : W = v := Subtype.ext (h.trans (unit_level U () _))
  change (g.hom ()).map _ W _ (fun _ => X.obj.structureMap W W _ (y, OnePoint.some 0)) = _
  rw [X.obj.structureMap_self]

/-- `desc g` is the only map with `φ ∘ η = g`. -/
theorem desc_unique (g : TwistedSmashPowerHom ((unitSigma U).aug 1) X.obj Y.obj) (φ : X ⟶ Y)
    (hφ : ∀ t V W h x, φ.hom.map W (((unitHom X.obj).hom t).map V W h x) =
      (g.hom t).map V W h x) : φ = desc g := by
  apply ObjectProperty.hom_ext
  apply Prespectrum.Hom.ext
  funext W
  ext x
  have := hφ () (fun _ => W) W (unit_level U () fun _ => W).symm fun _ => x
  change φ.hom.map W (X.obj.structureMap W W _ (x, OnePoint.some 0)) = _ at this
  rw [X.obj.structureMap_self] at this
  exact this

variable (X)

/-- The summand inclusions `ιₙ : I[n] ⋉ X^(n) → X` of `F_I(X) = X`. -/
def freeUnit (n : ℕ) : TwistedSmashPowerHom ((unitSigma U).aug n) X.obj X.obj :=
  match n with
  | 1 => unitHom X.obj
  | 0 => twistedOfIsEmpty _ _ _
  | _ + 2 => twistedOfIsEmpty _ _ _

/-- Every map out of `I[1] ⋉ X^(1)` is `Σ₁`-invariant. -/
theorem isInvariant_one {Z : Prespectrum.{u, v} 𝕌}
    (g : TwistedSmashPowerHom ((unitSigma U).aug 1) X.obj Z) : g.IsInvariant := by
  intro σ c V W h h' x
  obtain rfl := Subsingleton.elim σ 1
  rfl

/-- The free `I`-algebra on `X`: `F_I(X) = X`. -/
def unitFree : FreeAlgebra (unitSigma U) X where
  spectrum := X
  unit := freeUnit X
  unit_isInvariant n := match n with
    | 1 => isInvariant_one X _
    | 0 => fun _ c => isEmptyElim c
    | _ + 2 => fun _ c => isEmptyElim c
  universal Y g _ := by
    refine ⟨desc (g 1), ?_, fun φ hφ => desc_unique (g 1) φ (hφ 1)⟩
    intro n c
    match n, c with
    | 1, c => exact desc_spec (g 1) c
    | 0, e => exact isEmptyElim e
    | _ + 2, e => exact isEmptyElim e

variable (U)

/-- The triple of the unit operad `I`: the identity monad, `I(X) = F_I(X) = X`. -/
def unitMonad : FreeAlgebraMonad.{u, v, 0} (unitSigma U) where
  toMonad := Monad.id _
  free X := unitFree X
  iso X := Iso.refl _
  map_unit {X Y} f n c V W h x := by
    match n, c with
    | 1, c =>
      change f.hom.map W (X.obj.structureMap (V 0) W _ (x 0, OnePoint.some 0)) =
        Y.obj.structureMap (V 0) W _ (f.hom.map (V 0) (x 0), OnePoint.some 0)
      exact f.hom.map_structureMap _ _ _ _
    | 0, e => exact isEmptyElim e
    | _ + 2, e => exact isEmptyElim e
  exists_one := ⟨(), fun X V h x => (X.obj.structureMap_self V x).symm⟩

end UnitOperad

section BoolSpectrum

open CoordinateFree OnePoint
open scoped Classical

local notation "𝕌ℝ" => (IndexingSet.univ : IndexingSet ℝ)

/-- `a ↦ [a ≠ ∞]` is continuous on the one-point compactification of a compact space, where `∞`
is isolated. -/
theorem continuous_decide_ne_infty {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    Continuous fun a : OnePoint X => decide (a ≠ ∞) := by
  refine continuous_discrete_rng.2 fun b => ?_
  cases b
  · have : (fun a : OnePoint X => decide (a ≠ ∞)) ⁻¹' {false} = {∞} := by ext a; simp
    rw [this, OnePoint.isOpen_iff_of_mem (Set.mem_singleton _)]
    simp [isCompact_univ]
  · have : (fun a : OnePoint X => decide (a ≠ ∞)) ⁻¹' {true} =
        Set.range ((↑) : X → OnePoint X) := by
      ext a; induction a using OnePoint.rec <;> simp
    rw [this]
    exact OnePoint.isOpenEmbedding_coe.isOpen_range

/-- The level `X_V` of `Ω^{ℝ-V} S⁰`: `S⁰ = {false, true}` at `V = ℝ`, the point `{false}` below. -/
abbrev BoolLevel (V : 𝕌ℝ) : Type := {b : Bool // b = true → V.1 = ⊤}

/-- The prespectrum `X_V = Ω^{ℝ-V} S⁰` over `U = ℝ`, `i(x, a) = x` for `a ≠ ∞`. -/
def boolPrespectrum : Prespectrum.{0, 0} 𝕌ℝ where
  space := BoolLevel
  base _ := ⟨false, fun h => absurd h Bool.false_ne_true⟩
  structureMap V W h :=
    { toFun := fun p => ⟨p.1.1 && decide (p.2 ≠ ∞), fun hb =>
        eq_top_mono h (p.1.2 (by simp only [Bool.and_eq_true] at hb; exact hb.1))⟩
      continuous_toFun := by
        refine continuous_prod_of_discrete_left.2 fun x => continuous_induced_rng.2 ?_
        show Continuous fun a : OnePoint ↥(W.1 ⊓ V.1ᗮ) => x.1 && decide (a ≠ ∞)
        by_cases hx : x.1 = true
        · have hV := x.2 hx
          have key : ∀ y : ℝ, y ∈ V.1ᗮ → y = 0 := by
            intro y hy
            rw [hV] at hy
            exact inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 hy y Submodule.mem_top)
          have : Subsingleton ↥(W.1 ⊓ V.1ᗮ) := ⟨fun a b =>
            Subtype.ext ((key _ a.2.2).trans (key _ b.2.2).symm)⟩
          have hf : (fun a : OnePoint ↥(W.1 ⊓ V.1ᗮ) => x.1 && decide (a ≠ ∞)) =
              fun a => decide (a ≠ ∞) := by funext a; simp [hx]
          exact hf ▸ continuous_decide_ne_infty
        · simp only [Bool.not_eq_true] at hx
          have hf : (fun a : OnePoint ↥(W.1 ⊓ V.1ᗮ) => x.1 && decide (a ≠ ∞)) =
              fun _ => false := by funext a; simp [hx]
          exact hf ▸ continuous_const }
  structureMap_base _ _ _ _ := rfl
  structureMap_infty _ _ _ _ := Subtype.ext (by simp)
  structureMap_self _ _ := Subtype.ext (by simp)
  structureMap_trans _ _ _ _ _ _ _ _ := Subtype.ext (by simp)

instance (V : 𝕌ℝ) : DiscreteTopology (boolPrespectrum.space V) :=
  inferInstanceAs (DiscreteTopology (BoolLevel V))

/-- The value of `i_{V,W}`. -/
@[simp] theorem boolPrespectrum_structureMap_val (V W : 𝕌ℝ) (h : V.1 ≤ W.1)
    (p : boolPrespectrum.space V × OnePoint ↥(W.1 ⊓ V.1ᗮ)) :
    (boolPrespectrum.structureMap V W h p).1 = (p.1.1 && decide (p.2 ≠ ∞)) := rfl

/-- `X_V = Ω^{ℝ-V} S⁰` is a spectrum: `î_{V,W}` is inverted by evaluation at `0 ∈ S^{W-V}`. -/
theorem boolPrespectrum_isSpectrum : Prespectrum.IsSpectrum boolPrespectrum := by
  intro V W h
  have : FiniteDimensional ℝ V.1 := V.2
  have hconst : ∀ (φ : ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ))
      (boolPrespectrum.base W)) (a : ↥(W.1 ⊓ V.1ᗮ)),
      φ.1 (a : OnePoint _) = φ.1 ((0 : ↥(W.1 ⊓ V.1ᗮ)) : OnePoint _) :=
    fun φ a => PreconnectedSpace.constant inferInstance
      (φ.1.continuous.comp OnePoint.continuous_coe) (x := a) (y := 0)
  have hinv : ∀ φ : ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ))
      (boolPrespectrum.base W), (φ.1 ((0 : ↥(W.1 ⊓ V.1ᗮ)) : OnePoint _)).1 = true → V.1 = ⊤ := by
    intro φ hφ
    by_contra hV
    have hS : W.1 ⊓ V.1ᗮ ≠ ⊥ := by
      intro hS
      have := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection h
      rw [show V.1ᗮ ⊓ W.1 = ⊥ by rw [inf_comm]; exact hS, sup_bot_eq] at this
      exact hV (this.trans ((φ.1 ((0 : ↥(W.1 ⊓ V.1ᗮ)) : OnePoint _)).2 hφ))
    have : Nontrivial ↥(W.1 ⊓ V.1ᗮ) := Submodule.nontrivial_iff_ne_bot.2 hS
    have h0 : φ.1 ((0 : ↥(W.1 ⊓ V.1ᗮ)) : OnePoint _) = φ.1 ∞ :=
      PreconnectedSpace.constant inferInstance φ.1.continuous
    rw [h0, φ.2] at hφ
    exact Bool.false_ne_true hφ
  let e : boolPrespectrum.space V ≃ₜ ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ))
      (boolPrespectrum.base W) :=
    { toFun := boolPrespectrum.adjointStructureMap V W h
      invFun := fun φ => ⟨(φ.1 ((0 : ↥(W.1 ⊓ V.1ᗮ)) : OnePoint _)).1, hinv φ⟩
      left_inv := fun x => Subtype.ext (by
        change (boolPrespectrum.structureMap V W h
          (x, ((0 : ↥(W.1 ⊓ V.1ᗮ)) : OnePoint _))).1 = x.1
        simp)
      right_inv := fun φ => Subtype.ext (ContinuousMap.ext fun a => by
        induction a using OnePoint.rec with
        | infty => exact (boolPrespectrum.structureMap_infty V W h _).trans φ.2.symm
        | coe a =>
          refine Subtype.ext ?_
          change (boolPrespectrum.structureMap V W h (_, (a : OnePoint _))).1 = _
          rw [boolPrespectrum_structureMap_val, hconst φ a]
          simp)
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have h1 : Continuous fun φ : ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ))
            (boolPrespectrum.base W) => φ.1 (OnePoint.some (0 : ↥(W.1 ⊓ V.1ᗮ))) :=
          (continuous_eval_const _).comp continuous_subtype_val
        exact continuous_subtype_val.comp h1 }
  exact e.isHomeomorph

/-- The spectrum `Ω^{ℝ-V} S⁰` over `U = ℝ` (`X_ℝ = S⁰`, `X_0 = *`). -/
def boolSpectrum : Spectrum.{0, 0} 𝕌ℝ := ⟨boolPrespectrum, boolPrespectrum_isSpectrum⟩

end BoolSpectrum

section Cotriple

open CoordinateFree

/-- The free `I`-algebra `X = F_I(Ω^{ℝ-V} S⁰)` on the spectrum `Ω^{ℝ-V} S⁰` over `U = ℝ`. -/
def boolAlg : (unitMonad ℝ).toMonad.Algebra := (unitMonad ℝ).toMonad.free.obj boolSpectrum

/-- The comonad `FU` of the free–forgetful adjunction of the unit-operad triple. -/
abbrev boolComonad : Comonad (unitMonad ℝ).toMonad.Algebra := (unitMonad ℝ).toMonad.adj.toComonad

/-- `FU(X) = X` for the identity monad. -/
theorem comonad_obj_boolAlg : boolComonad.obj boolAlg = boolAlg := rfl

/-- `(FU)ⁿ X = X`. -/
theorem barObj_eq (n : ℕ) : boolComonad.barObj boolAlg n = boolAlg :=
  match n with
  | 0 => rfl
  | n + 1 => (congrArg boolComonad.obj (barObj_eq n)).trans comonad_obj_boolAlg

/-- The counit of `FU` at `X` is the identity. -/
theorem counit_heq (A : (unitMonad ℝ).toMonad.Algebra) (hA : A = boolAlg) :
    boolComonad.ε.app A ≍ 𝟙 boolAlg := by
  subst hA
  exact heq_of_eq (by ext; rfl)

/-- The comultiplication of `FU` at `X` is the identity. -/
theorem comul_heq (A : (unitMonad ℝ).toMonad.Algebra) (hA : A = boolAlg) :
    boolComonad.δ.app A ≍ 𝟙 boolAlg := by
  subst hA
  exact heq_of_eq (by ext; rfl)

/-- `FU` preserves identities of `X`. -/
theorem map_heq {A B : (unitMonad ℝ).toMonad.Algebra} (hA : A = boolAlg) (hB : B = boolAlg)
    (g : A ⟶ B) (hg : g ≍ 𝟙 boolAlg) : boolComonad.map g ≍ 𝟙 boolAlg := by
  subst hA hB
  obtain rfl := eq_of_heq hg
  exact heq_of_eq (boolComonad.map_id _)

/-- Every face of the bar construction of `X` is the identity. -/
theorem barFace_heq (k : ℕ) (i : Fin (k + 1)) : boolComonad.barFace boolAlg k i ≍ 𝟙 boolAlg :=
  match k, i with
  | 0, ⟨0, _⟩ => counit_heq _ (barObj_eq 0)
  | k + 1, ⟨0, _⟩ => counit_heq _ (barObj_eq (k + 1))
  | k + 1, ⟨i + 1, h⟩ =>
    map_heq (barObj_eq _) (barObj_eq _) _ (barFace_heq k ⟨i, by omega⟩)
  | 0, ⟨_ + 1, h⟩ => absurd h (by omega)

/-- Every degeneracy of the bar construction of `X` is the identity. -/
theorem barDegeneracy_heq (k : ℕ) (i : Fin (k + 1)) :
    boolComonad.barDegeneracy boolAlg k i ≍ 𝟙 boolAlg :=
  match k, i with
  | 0, ⟨0, _⟩ => comul_heq _ (barObj_eq 0)
  | k + 1, ⟨0, _⟩ => comul_heq _ (barObj_eq (k + 1))
  | k + 1, ⟨i + 1, h⟩ =>
    map_heq (barObj_eq _) (barObj_eq _) _ (barDegeneracy_heq k ⟨i, by omega⟩)
  | 0, ⟨_ + 1, h⟩ => absurd h (by omega)

/-- A map between two names of `X` that is the identity, conjugated by those names. -/
theorem id_eq_conj {A B : (unitMonad ℝ).toMonad.Algebra} (g : A ⟶ B) (hA : A = boolAlg)
    (hB : B = boolAlg) (hg : g ≍ 𝟙 boolAlg) :
    𝟙 boolAlg = (eqToIso hA.symm).hom ≫ g ≫ (eqToIso hB.symm).inv := by
  subst hA hB
  obtain rfl := eq_of_heq hg
  simp

/-- The cotriple resolution `I^{•+1}X → X` of `X = F_I(Ω^{ℝ-V} S⁰)`: `Iⁿ⁺¹X = X`, every face,
degeneracy and the augmentation the identity. -/
def boolResolution : (unitMonad ℝ).CotripleResolution boolAlg where
  toAugmented := { left := (Functor.const _).obj boolAlg, right := boolAlg, hom := 𝟙 _ }
  iso n := eqToIso (barObj_eq (n + 1)).symm
  isoRight := Iso.refl _
  δ_eq n i := id_eq_conj _ (barObj_eq _) (barObj_eq _) (barFace_heq (n + 1) i)
  σ_eq n i := id_eq_conj _ (barObj_eq _) (barObj_eq _) (barDegeneracy_heq n i)
  hom_eq := id_eq_conj _ (barObj_eq _) rfl (barFace_heq 0 0)

/-- The graded homotopy functors `π_t` on based spaces: `π_{n+2}` of `homotopyGroupFunctor`. -/
abbrev piGradedZero : ℤ → PointedTopCat.{0} ⥤ AddCommGrpCat.{0} :=
  piGraded fun n ↦ homotopyGroupFunctor.{0} n

end Cotriple

section GSmash

open CoordinateFree OnePoint

/-- The zero inner-product space `ℝ⁰`. -/
abbrev R0 : Type := EuclideanSpace ℝ (Fin 0)

/-- `univ` in `ℝ⁰`: its one member is `0`. -/
abbrev univR0 : IndexingSet R0 := IndexingSet.univ

instance : Subsingleton R0 := ⟨fun _ _ => PiLp.ext fun i => i.elim0⟩

/-- Any two subspaces of `ℝ⁰` agree. -/
theorem submodule_R0_eq (A B : Submodule ℝ R0) : A = B := by
  rw [(Submodule.eq_bot_of_subsingleton : A = ⊥), (Submodule.eq_bot_of_subsingleton : B = ⊥)]

instance : Subsingleton univR0 := ⟨fun V W => Subtype.ext (submodule_R0_eq _ _)⟩

instance (V W : univR0) : DiscreteTopology (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := by
  have : Finite (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := inferInstanceAs (Finite (Option _))
  infer_instance

/-- Over `univ` in `ℝ⁰` every prespectrum is a spectrum. -/
theorem isSpectrum_R0 (X : Prespectrum.{0, 0} univR0) : Prespectrum.IsSpectrum X := by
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

variable (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {Y : Type} [TopologicalSpace Y] (y₀ : Y)

/-- The relation collapsing `G × y₀` to a point. -/
def smashSetoid : Setoid (G × Y) where
  r p q := p = q ∨ (p.2 = y₀ ∧ q.2 = y₀)
  iseqv :=
    { refl := fun _ => .inl rfl
      symm := fun h => h.elim (fun e => .inl e.symm) fun e => .inr ⟨e.2, e.1⟩
      trans := fun h₁ h₂ => h₁.elim (fun e => e ▸ h₂) fun e₁ => h₂.elim (fun e => e ▸ .inr e₁)
        fun e₂ => .inr ⟨e₁.1, e₂.2⟩ }

/-- The half-smash `G₊ ∧ Y = ⋁_G Y` of the discrete group `G` with a based space. -/
abbrev GSmash : Type := Quotient (smashSetoid G y₀)

variable {G y₀}

/-- The class `g ∧ y`. -/
abbrev smk (g : G) (y : Y) : GSmash G y₀ := Quotient.mk _ (g, y)

/-- `g ∧ y₀ = g' ∧ y₀`. -/
theorem smk_base (g g' : G) : (smk g y₀ : GSmash G y₀) = smk g' y₀ :=
  Quotient.sound (.inr ⟨rfl, rfl⟩)

theorem continuous_smk : Continuous fun p : G × Y => (smk p.1 p.2 : GSmash G y₀) :=
  continuous_quotient_mk'

theorem continuous_smk_right (g : G) : Continuous fun y : Y => (smk g y : GSmash G y₀) :=
  continuous_smk.comp (continuous_const.prodMk continuous_id)

/-- Maps out of `G₊ ∧ Y` are continuous once they are so on each wedge summand. -/
theorem continuous_lift {Z : Type} [TopologicalSpace Z] (f : G × Y → Z)
    (hf : ∀ g, Continuous fun y => f (g, y)) (hs : ∀ a b, smashSetoid G y₀ a b → f a = f b) :
    Continuous (Quotient.lift (s := smashSetoid G y₀) f hs) :=
  Continuous.quotient_lift (continuous_prod_of_discrete_left.2 hf) _

variable {Y' : Type} [TopologicalSpace Y'] {y₀' : Y'}

/-- `1 ∧ f : G₊ ∧ Y → G₊ ∧ Y'` for a based map `f`. -/
def smashMap (f : Y → Y') (hf : f y₀ = y₀') : GSmash G y₀ → GSmash G y₀' :=
  Quotient.lift (fun q => smk q.1 (f q.2)) fun a b h => h.elim (fun e => by rw [e])
    fun e => by simp only [e.1, e.2, hf]; exact smk_base _ _

theorem continuous_smashMap {f : Y → Y'} (hf : Continuous f) (h : f y₀ = y₀') :
    Continuous (smashMap (G := G) f h) :=
  continuous_lift (fun q : G × Y => (smk q.1 (f q.2) : GSmash G y₀'))
    (fun g => (continuous_smk_right g).comp hf) _

/-- Left multiplication `h ∧ y ↦ gh ∧ y` on `G₊ ∧ Y`. -/
def smashMulAux (g : G) : GSmash G y₀ → GSmash G y₀ :=
  Quotient.lift (s := smashSetoid G y₀) (fun r => (smk (g * r.1) r.2 : GSmash G y₀))
    fun a b (h : a = b ∨ (a.2 = y₀ ∧ b.2 = y₀)) => h.elim (fun e => by rw [e])
      fun e => by simp only [e.1, e.2]; exact smk_base _ _

theorem continuous_smashMulAux (g : G) : Continuous (smashMulAux (y₀ := y₀) g) :=
  continuous_lift (fun r : G × Y => (smk (g * r.1) r.2 : GSmash G y₀))
    (fun h => continuous_smk_right (g * h)) _

/-- Multiplication `G₊ ∧ G₊ ∧ Y → G₊ ∧ Y`, `g ∧ h ∧ y ↦ gh ∧ y`. -/
def smashMul : GSmash G (smk (1 : G) y₀ : GSmash G y₀) → GSmash G y₀ :=
  Quotient.lift (s := smashSetoid G (smk (1 : G) y₀ : GSmash G y₀))
    (fun q => smashMulAux q.1 q.2)
    fun a b (h : a = b ∨ (a.2 = _ ∧ b.2 = _)) => h.elim (fun e => by rw [e])
      fun e => by simp only [e.1, e.2]; exact smk_base _ _

theorem continuous_smashMul : Continuous (smashMul (G := G) (y₀ := y₀)) :=
  continuous_lift (fun q : G × GSmash G y₀ => smashMulAux q.1 q.2)
    (fun g => continuous_smashMulAux g) _

/-- The prespectrum `(G₊ ∧ X)_V = G₊ ∧ X_V` over `ℝ⁰`, `i(g ∧ x, a) = g ∧ i(x, a)`. -/
def smashPre (X : Prespectrum.{0, 0} univR0) : Prespectrum.{0, 0} univR0 where
  space V := GSmash G (X.base V)
  base V := smk 1 (X.base V)
  structureMap V W h := ⟨fun p => smashMap (G := G) (fun x => X.structureMap V W h (x, p.2))
      (X.structureMap_base V W h p.2) p.1,
    continuous_prod_of_discrete_right.2 fun a =>
      continuous_smashMap (G := G) ((X.structureMap V W h).continuous.comp
        (continuous_id.prodMk continuous_const)) _⟩
  structureMap_base V W h a := by
    change smk 1 (X.structureMap V W h (X.base V, a)) = _
    rw [X.structureMap_base]
  structureMap_infty V W h p := by
    induction p using Quotient.inductionOn with | _ q
    change smk q.1 (X.structureMap V W h (q.2, ∞)) = _
    rw [X.structureMap_infty]
    exact smk_base _ _
  structureMap_self V p := by
    induction p using Quotient.inductionOn with | _ q
    change smk q.1 (X.structureMap V V le_rfl (q.2, _)) = _
    rw [X.structureMap_self]
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ p a b := by
    induction p using Quotient.inductionOn with | _ q
    change smk q.1 (X.structureMap V₂ V₃ h₂₃ (X.structureMap V₁ V₂ h₁₂ (q.2, _), _)) =
      smk q.1 (X.structureMap V₁ V₃ _ (q.2, _))
    rw [X.structureMap_trans]

/-- The map `G₊ ∧ f` of prespectra over `ℝ⁰`. -/
def smashPreMap {X X' : Prespectrum.{0, 0} univR0} (f : X ⟶ X') :
    smashPre (G := G) X ⟶ smashPre (G := G) X' where
  map V := ⟨smashMap (G := G) (f.map V) (f.map_base V),
    continuous_smashMap (G := G) (f.map V).continuous _⟩
  map_base V := congrArg (smk 1) (f.map_base V)
  map_structureMap V W h p := by
    obtain ⟨p, a⟩ := p
    induction p using Quotient.inductionOn with | _ q
    change smk q.1 (f.map W (X.structureMap V W h (q.2, a))) = smk q.1 (X'.structureMap V W h _)
    rw [f.map_structureMap]

/-- The unit `X → G₊ ∧ X`, `x ↦ 1 ∧ x`. -/
def smashPreUnit (X : Prespectrum.{0, 0} univR0) : X ⟶ smashPre (G := G) X where
  map V := ⟨fun x => smk 1 x, continuous_smk_right 1⟩
  map_base _ := rfl
  map_structureMap _ _ _ _ := rfl

/-- The multiplication `G₊ ∧ G₊ ∧ X → G₊ ∧ X`. -/
def smashPreMul (X : Prespectrum.{0, 0} univR0) :
    smashPre (G := G) (smashPre (G := G) X) ⟶ smashPre (G := G) X where
  map V := ⟨smashMul, continuous_smashMul⟩
  map_base V := congrArg (fun g => (smk g (X.base V) : GSmash G _)) (mul_one (1 : G))
  map_structureMap V W h p := by
    obtain ⟨p, a⟩ := p
    induction p using Quotient.inductionOn with | _ q
    obtain ⟨g, r⟩ := q
    induction r using Quotient.inductionOn with | _ r
    rfl

/-- Two maps of prespectra agreeing on points agree. -/
theorem preHom_ext {X X' : Prespectrum.{0, 0} univR0} {f f' : X ⟶ X'}
    (h : ∀ V x, f.map V x = f'.map V x) : f = f' :=
  Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext (h V))

variable (G) in
/-- The monad `X ↦ G₊ ∧ X` on spectra over `ℝ⁰`. -/
def smashMonad : Monad (Spectrum.{0, 0} univR0) where
  obj X := ⟨smashPre (G := G) X.obj, isSpectrum_R0 _⟩
  map f := ObjectProperty.homMk (smashPreMap f.hom)
  map_id X := ObjectProperty.hom_ext _ (preHom_ext fun V p => by
    induction p using Quotient.inductionOn with | _ q
    rfl)
  map_comp f g := ObjectProperty.hom_ext _ (preHom_ext fun V p => by
    induction p using Quotient.inductionOn with | _ q
    rfl)
  η := { app X := ObjectProperty.homMk (smashPreUnit X.obj) }
  μ := { app X := ObjectProperty.homMk (smashPreMul X.obj)
         naturality X X' f := ObjectProperty.hom_ext _ (preHom_ext fun V p => by
           induction p using Quotient.inductionOn with | _ q
           obtain ⟨g, r⟩ := q
           induction r using Quotient.inductionOn with | _ r
           rfl) }
  assoc X := ObjectProperty.hom_ext _ (preHom_ext fun V p => by
    induction p using Quotient.inductionOn with | _ q
    obtain ⟨g, r⟩ := q
    induction r using Quotient.inductionOn with | _ r
    obtain ⟨h, s⟩ := r
    induction s using Quotient.inductionOn with | _ s
    change smk (g * (h * s.1)) s.2 = smk (g * h * s.1) s.2
    rw [mul_assoc])
  left_unit X := ObjectProperty.hom_ext _ (preHom_ext fun V p => by
    induction p using Quotient.inductionOn with | _ q
    change smk (1 * q.1) q.2 = smk q.1 q.2
    rw [one_mul])
  right_unit X := ObjectProperty.hom_ext _ (preHom_ext fun V p => by
    induction p using Quotient.inductionOn with | _ q
    change smk (q.1 * 1) q.2 = smk q.1 q.2
    rw [mul_one])

end GSmash

section GOperad

open CoordinateFree OnePoint

variable (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- The operations of `C_G`: `C_G[1] = G`, `C_G[n] = ∅` for `n ≠ 1`. -/
def gOps (n : ℕ) : Type :=
  match n with
  | 1 => G
  | _ => Empty

instance (n : ℕ) : TopologicalSpace (gOps G n) := ⊥

instance (n : ℕ) : DiscreteTopology (gOps G n) := ⟨rfl⟩

instance : IsEmpty (gOps G 0) := inferInstanceAs (IsEmpty Empty)

instance (n : ℕ) : IsEmpty (gOps G (n + 2)) := inferInstanceAs (IsEmpty Empty)

/-- The augmentation of `C_G`: every `g ∈ G = C_G[1]` lies over `ℝ⁰¹ ≅ ℝ⁰`. -/
def gAug (n : ℕ) (c : gOps G n) :
    LinearIsometrySpace (PiLp 2 fun _ : Fin n => R0) R0 :=
  match n, c with
  | 1, _ => iota R0
  | 0, e => isEmptyElim e
  | _ + 2, e => isEmptyElim e

/-- The `Σ`-object `C_G` over `L` (`U = ℝ⁰`): `C_G[1] = G` over `ℝ⁰¹ ≅ ℝ⁰`, `C_G[n] = ∅` for
`n ≠ 1`; its free algebras are `G₊ ∧ X`. -/
def gSigma : SigmaObjectOverL.{0, 0} R0 where
  ops := gOps G
  act c _ := c
  act_one _ := rfl
  act_mul _ _ _ := rfl
  continuous_act _ := continuous_id
  aug n := ⟨gAug G n, continuous_bot⟩
  aug_act {n} c σ := by
    match n, c with
    | 1, c =>
      obtain rfl := Subsingleton.elim σ 1
      exact (permRight_one R0 _).symm
    | 0, e => exact isEmptyElim e
    | _ + 2, e => exact isEmptyElim e

instance : IsEmpty ((gSigma G).ops 0) := inferInstanceAs (IsEmpty Empty)

instance (n : ℕ) : DiscreteTopology ((gSigma G).ops n) :=
  inferInstanceAs (DiscreteTopology (gOps G n))

/-- An operation of `C_G[1]` as an element of `G`. -/
abbrev toG (t : (gSigma G).ops 1) : G := t

/-- An element of `G` as an operation of `C_G[1]`. -/
abbrev ofG (g : G) : (gSigma G).ops 1 := g

instance (n : ℕ) : IsEmpty ((gSigma G).ops (n + 2)) := inferInstanceAs (IsEmpty Empty)

variable {G}

/-- The Thom-space pieces over a compact `K ⊆ G` are finite and discrete. -/
theorem discrete_thom {T : Type} [TopologicalSpace T] [DiscreteTopology T] (K : Set T)
    (hK : IsCompact K) (W : univR0) (P : T × W.1 → Prop) :
    DiscreteTopology (OnePoint {p : T × W.1 // p.1 ∈ K ∧ P p}) := by
  have : Finite K := hK.finite_of_discrete.to_subtype
  have : Finite W.1 := Finite.of_subsingleton
  have : Finite {p : T × W.1 // p.1 ∈ K ∧ P p} :=
    Finite.of_injective (fun p => ((⟨p.1.1, p.2.1⟩ : K), p.1.2)) fun a b h => by
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2)
  have : Finite (OnePoint {p : T × W.1 // p.1 ∈ K ∧ P p}) := inferInstanceAs (Finite (Option _))
  infer_instance

/-- The inclusion `X → G₊ ∧ X` of the summand `g`. -/
def smashInj (X : Prespectrum.{0, 0} univR0) (g : G) : X ⟶ smashPre (G := G) X where
  map V := ⟨fun x => smk g x, continuous_smk_right g⟩
  map_base _ := smk_base _ _
  map_structureMap _ _ _ _ := rfl

/-- The summand `ι₁ : G ⋉ X^(1) → G₊ ∧ X`, `g, x ↦ g ∧ x`. -/
def gUnitHom (X : Prespectrum.{0, 0} univR0) :
    TwistedSmashPowerHom ((gSigma G).aug 1) X (smashPre (G := G) X) where
  hom t :=
    { map := fun V W h => ((smashInj X (toG G t)).map W).comp ((idSmash X).map V W h)
      map_base := fun V W h x i hx => by
        change smk (toG G t) ((idSmash X).map V W h x) = _
        rw [(idSmash X).map_base V W h x i hx]
        exact smk_base _ _
      map_structureMap := fun V V' hV W W' h h' hW x a b hb =>
        congrArg (smk (toG G t)) ((idSmash X).map_structureMap V V' hV W W' h h' hW x a b hb) }
  continuous_thom K hK V W hK' := by
    have := discrete_thom K hK W
    refine continuous_prod_of_discrete_left.2 fun q => ?_
    induction q using OnePoint.rec with
    | infty => exact continuous_const
    | coe p =>
      exact ((smashPre (G := G) X).structureMap _ W _).continuous.comp
        (((continuous_smk_right _).comp (((X.structureMap _ _ _).continuous.comp
          ((continuous_apply (0 : Fin 1)).prodMk continuous_const)))).prodMk continuous_const)

variable (X : Spectrum.{0, 0} univR0)

/-- The summand inclusions `ιₙ : C_G[n] ⋉ X^(n) → G₊ ∧ X`. -/
def gFreeUnit (n : ℕ) :
    TwistedSmashPowerHom ((gSigma G).aug n) X.obj (smashPre (G := G) X.obj) :=
  match n with
  | 1 => gUnitHom X.obj
  | 0 => twistedOfIsEmpty _ _ _
  | _ + 2 => twistedOfIsEmpty _ _ _

variable {X} {Y : Spectrum.{0, 0} univR0}

/-- The level `V` of the map `G₊ ∧ X → Y` of a map `g : G ⋉ X^(1) → Y`. -/
def gDescFun (g : TwistedSmashPowerHom ((gSigma G).aug 1) X.obj Y.obj) (V : univR0) :
    GSmash G (X.obj.base V) → Y.obj.space V :=
  Quotient.lift (s := smashSetoid G (X.obj.base V))
    (fun q => (g.hom (ofG G q.1)).map (fun _ => V) V (iota_level R0 fun _ => V).symm fun _ => q.2)
    fun a b (h : a = b ∨ (a.2 = _ ∧ b.2 = _)) => h.elim (fun e => by rw [e]) fun e =>
      ((g.hom (ofG G a.1)).map_base _ V _ _ 0 e.1).trans
        ((g.hom (ofG G b.1)).map_base _ V _ _ 0 e.2).symm

/-- The map `G₊ ∧ X → Y` of a map `g : G ⋉ X^(1) → Y`: `t ∧ x ↦ g_t(x)`. -/
def gDesc (g : TwistedSmashPowerHom ((gSigma G).aug 1) X.obj Y.obj) :
    (smashMonad G).obj X ⟶ Y :=
  ObjectProperty.homMk
    { map := fun V => ⟨gDescFun g V, continuous_lift _ (fun t =>
        ((g.hom (ofG G t)).map _ V _).continuous.comp (continuous_pi fun _ => continuous_id)) _⟩
      map_base := fun V => (g.hom (ofG G 1)).map_base _ V _ _ 0 rfl
      map_structureMap := fun V W h p => by
        obtain ⟨p, a⟩ := p
        induction p using Quotient.inductionOn with | _ q
        obtain ⟨t, x⟩ := q
        induction a using OnePoint.rec with
        | infty =>
          change gDescFun g W (smk (G := G) t (X.obj.structureMap V W h (x, ∞))) =
            Y.obj.structureMap V W h (_, ∞)
          rw [X.obj.structureMap_infty, Y.obj.structureMap_infty]
          exact (g.hom (ofG G t)).map_base _ W _ _ 0 rfl
        | coe a =>
          exact (g.hom (ofG G t)).map_structureMap (fun _ => V) (fun _ => W) (fun _ => h) V W
            (iota_level R0 fun _ => V).symm (iota_level R0 fun _ => W).symm h (fun _ => x)
            (fun _ => a) a (Subsingleton.elim _ _) }

/-- `gDesc g ∘ ι₁ = g`. -/
theorem gDesc_spec (g : TwistedSmashPowerHom ((gSigma G).aug 1) X.obj Y.obj) (t : gOps G 1)
    (V : Fin 1 → univR0) (W : univR0)
    (h : W.1 = (IndexingSet.imageLevel ((gSigma G).aug 1 t) V).1)
    (x : ∀ i, X.obj.space (V i)) :
    (gDesc g).hom.map W (((gUnitHom X.obj).hom t).map V W h x) = (g.hom t).map V W h x := by
  revert W
  refine fin_one_cases (fun V x => ∀ W h, (gDesc g).hom.map W
    (((gUnitHom X.obj).hom t).map V W h x) = (g.hom t).map V W h x) ?_ V x
  intro v y W h
  obtain rfl : W = v := Subsingleton.elim _ _
  change (g.hom t).map _ W _ (fun _ => X.obj.structureMap W W _ (y, OnePoint.some 0)) = _
  rw [X.obj.structureMap_self]

/-- `gDesc g` is the only map with `φ ∘ ι₁ = g`. -/
theorem gDesc_unique (g : TwistedSmashPowerHom ((gSigma G).aug 1) X.obj Y.obj)
    (φ : (smashMonad G).obj X ⟶ Y)
    (hφ : ∀ t V W h x, φ.hom.map W (((gUnitHom X.obj).hom t).map V W h x) =
      (g.hom t).map V W h x) : φ = gDesc g := by
  apply ObjectProperty.hom_ext
  refine preHom_ext fun W p => ?_
  induction p using Quotient.inductionOn with | _ q
  obtain ⟨t, x⟩ := q
  have := hφ t (fun _ => W) W (iota_level R0 fun _ => W).symm fun _ => x
  change φ.hom.map W (smk (toG G t) (X.obj.structureMap W W _ (x, OnePoint.some 0))) = _ at this
  rw [X.obj.structureMap_self] at this
  exact this

/-- Every map out of `G ⋉ X^(1)` is `Σ₁`-invariant. -/
theorem gIsInvariant_one {Z : Prespectrum.{0, 0} univR0}
    (g : TwistedSmashPowerHom ((gSigma G).aug 1) X.obj Z) : g.IsInvariant := by
  intro σ c V W h h' x
  obtain rfl := Subsingleton.elim σ 1
  rfl

variable (X) in
/-- The free `C_G`-algebra on `X`: `F_{C_G}(X) = G₊ ∧ X`. -/
def gFree : FreeAlgebra (gSigma G) X where
  spectrum := (smashMonad G).obj X
  unit := gFreeUnit X
  unit_isInvariant n := match n with
    | 1 => gIsInvariant_one _
    | 0 => fun _ c => isEmptyElim c
    | _ + 2 => fun _ c => isEmptyElim c
  universal Y g _ := by
    refine ⟨gDesc (g 1), ?_, fun φ hφ => gDesc_unique (g 1) φ (hφ 1)⟩
    intro n c
    match n, c with
    | 1, c => exact gDesc_spec (g 1) c
    | 0, e => exact isEmptyElim e
    | _ + 2, e => exact isEmptyElim e

variable (G) in
/-- The triple of `C_G`: `X ↦ G₊ ∧ X`, unit `x ↦ 1 ∧ x`, multiplication from `G`. -/
def gTriple : FreeAlgebraMonad.{0, 0, 0} (gSigma G) where
  toMonad := smashMonad G
  free X := gFree X
  iso X := Iso.refl _
  map_unit {X Y} f n c V W h x := by
    match n, c with
    | 1, c =>
      change smk (toG G c) (f.hom.map W (X.obj.structureMap (V 0) W _ (x 0, OnePoint.some 0))) =
        smk (toG G c) (Y.obj.structureMap (V 0) W _ (f.hom.map (V 0) (x 0), OnePoint.some 0))
      rw [f.hom.map_structureMap]
    | 0, e => exact isEmptyElim e
    | _ + 2, e => exact isEmptyElim e
  exists_one := ⟨ofG G 1, fun X V h x =>
    congrArg (smk (1 : G)) (X.obj.structureMap_self V x).symm⟩

end GOperad

section FixedPoints

open CoordinateFree OnePoint

/-- The prespectrum over `ℝ⁰` of a based space `(Z, z)`: `X_V = Z`, `i(x, a) = x` for `a ≠ ∞`. -/
def constPre (Z : Type) [TopologicalSpace Z] (z : Z) : Prespectrum.{0, 0} univR0 where
  space _ := Z
  base _ := z
  structureMap _ _ _ := ⟨fun p => p.2.elim z fun _ => p.1,
    continuous_prod_of_discrete_right.2 fun a => by
      induction a using OnePoint.rec with
      | infty => exact continuous_const
      | coe a => exact continuous_id⟩
  structureMap_base _ _ _ a := by induction a using OnePoint.rec <;> rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl

/-- The spectrum over `ℝ⁰` of a based space. -/
def constSpec (Z : Type) [TopologicalSpace Z] (z : Z) : Spectrum.{0, 0} univR0 :=
  ⟨constPre Z z, isSpectrum_R0 _⟩

variable {K K' : Type} [Group K] [TopologicalSpace K] [DiscreteTopology K]
  [Group K'] [TopologicalSpace K'] [DiscreteTopology K']
  {Y : Type} [TopologicalSpace Y] {y₀ : Y}

/-- `h ∧ y ↦ r(h) ∧ y` on half-smashes, for a map `r : K → K'`. -/
def reFun (r : K → K') : GSmash K y₀ → GSmash K' y₀ :=
  Quotient.lift (s := smashSetoid K y₀) (fun q => (smk (r q.1) q.2 : GSmash K' y₀))
    fun a b (h : a = b ∨ (a.2 = y₀ ∧ b.2 = y₀)) => h.elim (fun e => by rw [e])
      fun e => by simp only [e.1, e.2]; exact smk_base _ _

theorem continuous_reFun (r : K → K') : Continuous (reFun (y₀ := y₀) r) :=
  continuous_lift (fun q : K × Y => (smk (r q.1) q.2 : GSmash K' y₀))
    (fun h => continuous_smk_right (r h)) _

/-- The map `r₊ ∧ X : K₊ ∧ X → K'₊ ∧ X` of prespectra over `ℝ⁰`. -/
def rePre (r : K → K') (X : Prespectrum.{0, 0} univR0) :
    smashPre (G := K) X ⟶ smashPre (G := K') X where
  map V := ⟨reFun r, continuous_reFun r⟩
  map_base V := smk_base _ _
  map_structureMap V W h p := by
    obtain ⟨p, a⟩ := p
    induction p using Quotient.inductionOn with | _ q
    rfl

variable (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G]
  (S : Spectrum.{0, 0} univR0)

/-- The diagonal action `g ∧ h ∧ x ↦ (g h₀, …, g hₖ₋₁) ∧ x` of `G` on `(Gᵏ)₊ ∧ S`. -/
def hAct (k : ℕ) :
    smashPre (G := G) (smashPre (G := Fin k → G) S.obj) ⟶ smashPre (G := Fin k → G) S.obj where
  map V := ⟨Quotient.lift (s := smashSetoid G _)
      (fun q => reFun (fun h i => q.1 * h i) q.2)
      fun a b (h : a = b ∨ (a.2 = _ ∧ b.2 = _)) => h.elim (fun e => by rw [e])
        fun e => by simp only [e.1, e.2]; exact smk_base _ _,
    continuous_lift _ (fun g => continuous_reFun (K := Fin k → G) (fun h i => g * h i)) _⟩
  map_base V := smk_base _ _
  map_structureMap V W h p := by
    obtain ⟨p, a⟩ := p
    induction p using Quotient.inductionOn with | _ q
    obtain ⟨g, r⟩ := q
    induction r using Quotient.inductionOn with | _ r
    rfl

/-- The `gTriple G`-algebra `(Gᵏ)₊ ∧ S`, `G` acting diagonally on `Gᵏ`: the `(k-1)`-st level of
the cotriple resolution of the trivial `G`-spectrum `S` in homogeneous coordinates. -/
def hAlg (k : ℕ) : (gTriple G).toMonad.Algebra where
  A := (smashMonad (Fin k → G)).obj S
  a := ObjectProperty.homMk (hAct G S k)
  unit := ObjectProperty.hom_ext _ (preHom_ext fun V p => by
    induction p using Quotient.inductionOn with | _ q
    change smk (fun i => 1 * q.1 i) q.2 = smk q.1 q.2
    simp only [one_mul])
  assoc := ObjectProperty.hom_ext _ (preHom_ext fun V p => by
    induction p using Quotient.inductionOn with | _ q
    obtain ⟨g, r⟩ := q
    induction r using Quotient.inductionOn with | _ r
    obtain ⟨g', t⟩ := r
    induction t using Quotient.inductionOn with | _ t
    change smk (fun i => g * g' * t.1 i) t.2 = smk (fun i => g * (g' * t.1 i)) t.2
    simp only [mul_assoc])

variable {G S}

/-- The operator `h ↦ h ∘ f` of `f : Fin n → Fin m`, a map `(Gᵐ)₊ ∧ S ⟶ (Gⁿ)₊ ∧ S` of
`gTriple G`-algebras. -/
def pre {m n : ℕ} (f : Fin n → Fin m) : hAlg G S m ⟶ hAlg G S n where
  f := ObjectProperty.homMk (rePre (fun h => h ∘ f) S.obj)
  h := ObjectProperty.hom_ext _ (preHom_ext fun V p => by
    induction p using Quotient.inductionOn with | _ q
    obtain ⟨g, r⟩ := q
    induction r using Quotient.inductionOn with | _ r
    rfl)

/-- The inclusion `h ∧ x ↦ (1, h) ∧ x`, a map of spectra (not of algebras). -/
def inc (k : ℕ) : (hAlg G S k).A ⟶ (hAlg G S (k + 1)).A :=
  ObjectProperty.homMk (rePre (fun h => (Fin.cons (1 : G) h : Fin (k + 1) → G)) S.obj)

/-- Two maps of `gTriple G`-algebras agreeing on points agree. -/
theorem algHom_ext {A B : (gTriple G).toMonad.Algebra} {f f' : A ⟶ B}
    (h : ∀ V x, f.f.hom.map V x = f'.f.hom.map V x) : f = f' :=
  Monad.Algebra.Hom.ext (ObjectProperty.hom_ext _ (preHom_ext h))

theorem inc_pre_succAbove_zero (k : ℕ) :
    inc k ≫ (pre (S := S) (G := G) (Fin.succAbove (0 : Fin (k + 1)))).f = 𝟙 _ :=
  ObjectProperty.hom_ext _ (preHom_ext fun V p => by
    induction p using Quotient.inductionOn with | _ q
    rfl)

theorem inc_pre_succAbove_succ (k : ℕ) (i : Fin (k + 1)) :
    inc (k + 1) ≫ (pre (S := S) (G := G) (Fin.succAbove i.succ)).f =
      (pre (Fin.succAbove i)).f ≫ inc k :=
  ObjectProperty.hom_ext _ (preHom_ext fun V p => by
    induction p using Quotient.inductionOn with | _ q
    change smk _ q.2 = smk _ q.2
    congr 1
    funext j
    induction j using Fin.cases with
    | zero => simp
    | succ j => simp)

theorem inc_pre_predAbove_zero (k : ℕ) :
    inc k ≫ (pre (S := S) (G := G) (Fin.predAbove (0 : Fin (k + 1)))).f = inc k ≫ inc (k + 1) :=
  ObjectProperty.hom_ext _ (preHom_ext fun V p => by
    induction p using Quotient.inductionOn with | _ q
    change smk _ q.2 = smk _ q.2
    congr 1
    funext j
    induction j using Fin.cases with
    | zero => rfl
    | succ j => simp [Fin.predAbove_zero_succ])

theorem inc_pre_predAbove_succ (k : ℕ) (j : Fin (k + 1)) :
    inc (k + 1) ≫ (pre (S := S) (G := G) (Fin.predAbove j.succ)).f =
      (pre (Fin.predAbove j)).f ≫ inc (k + 2) :=
  ObjectProperty.hom_ext _ (preHom_ext fun V p => by
    induction p using Quotient.inductionOn with | _ q
    change smk _ q.2 = smk _ q.2
    congr 1
    funext l
    induction l using Fin.cases with
    | zero => rfl
    | succ l => simp)

/-- A map of `gTriple G`-algebras, on points. -/
theorem comp_apply' {A B C : (gTriple G).toMonad.Algebra} (f : A ⟶ B) (g : B ⟶ C) (V : univR0)
    (x : A.A.obj.space V) : (f ≫ g).f.hom.map V x = g.f.hom.map V (f.f.hom.map V x) :=
  rfl

/-- A map of `gTriple G`-algebras commutes with the actions, on points. -/
theorem hom_act {A B : (gTriple G).toMonad.Algebra} (φ : A ⟶ B) (V : univR0) (g : G)
    (x : A.A.obj.space V) :
    φ.f.hom.map V (A.a.hom.map V (smk g x)) = B.a.hom.map V (smk g (φ.f.hom.map V x)) :=
  (congrArg (fun F : (gTriple G).toMonad.obj A.A ⟶ B.A => F.hom.map V (smk g x)) φ.h).symm

/-- A map of `gTriple G`-algebras whose levels have continuous two-sided inverses is an
isomorphism. -/
theorem isIso_of_inverse {A B : (gTriple G).toMonad.Algebra} (φ : A ⟶ B)
    (ψ : ∀ V, B.A.obj.space V → A.A.obj.space V) (hψ : ∀ V, Continuous (ψ V))
    (h1 : ∀ V x, ψ V (φ.f.hom.map V x) = x) (h2 : ∀ V y, φ.f.hom.map V (ψ V y) = y) :
    IsIso φ := by
  let ψp : B.A.obj ⟶ A.A.obj :=
    { map := fun V => ⟨ψ V, hψ V⟩
      map_base := fun V => (congrArg (ψ V) (φ.f.hom.map_base V).symm).trans (h1 V _)
      map_structureMap := fun V W h p => by
        apply Function.LeftInverse.injective (h1 W)
        change φ.f.hom.map W (ψ W _) = φ.f.hom.map W (A.A.obj.structureMap V W h (ψ V p.1, p.2))
        rw [h2, φ.f.hom.map_structureMap, h2] }
  have : IsIso φ.f := ⟨⟨ObjectProperty.homMk ψp, ObjectProperty.hom_ext _ (preHom_ext h1),
    ObjectProperty.hom_ext _ (preHom_ext h2)⟩⟩
  exact Monad.algebra_iso_of_iso _ φ

variable (G S)

/-- The comonad `FU` of the free–forgetful adjunction of `gTriple G`. -/
abbrev gComonad : Comonad (gTriple G).toMonad.Algebra := (gTriple G).toMonad.adj.toComonad

/-- The comparison `(FU)ᵏ X ⟶ (Gᵏ)₊ ∧ S`, `X = (G⁰)₊ ∧ S`: the identity for `k = 0`, and for
`k + 1` the map of free algebras extending `inc ∘ φₖ`, so
`g ∧ b ↦ (g, g h₀, …, g hₖ₋₁) ∧ x` when `φₖ b = h ∧ x`. -/
def phi (k : ℕ) : (gComonad G).barObj (hAlg G S 0) k ⟶ hAlg G S k :=
  Nat.rec (motive := fun k => (gComonad G).barObj (hAlg G S 0) k ⟶ hAlg G S k) (𝟙 _)
    (fun k ψ => ((gTriple G).toMonad.adj.homEquiv
      ((gTriple G).toMonad.forget.obj ((gComonad G).barObj (hAlg G S 0) k))
      (hAlg G S (k + 1))).symm (ψ.f ≫ inc k)) k

variable {G S}

theorem phi_succ_apply (k : ℕ) (V : univR0) (g : G)
    (b : ((gComonad G).barObj (hAlg G S 0) k).A.obj.space V) :
    (phi G S (k + 1)).f.hom.map V (smk g b) =
      reFun (fun h i => g * h i) (reFun (fun h => (Fin.cons (1 : G) h : Fin (k + 1) → G))
        ((phi G S k).f.hom.map V b)) :=
  rfl

/-- `φ` carries the counit `ε = d₀` to the face `h ↦ h ∘ δ₀`. -/
theorem phi_counit (k : ℕ) :
    phi G S (k + 1) ≫ pre (Fin.succAbove 0) =
      (gComonad G).ε.app ((gComonad G).barObj (hAlg G S 0) k) ≫ phi G S k :=
  algHom_ext fun V x => by
    induction x using Quotient.inductionOn with | _ q
    obtain ⟨g, b⟩ := q
    change ((gComonad G).barObj (hAlg G S 0) k).A.obj.space V at b
    refine Eq.trans (b := (hAlg G S k).a.hom.map V (smk g ((phi G S k).f.hom.map V b)))
      (show reFun (fun t : Fin (k + 1) → G => t ∘ Fin.succAbove 0)
        (reFun (fun t i => g * t i) (reFun (fun t => (Fin.cons (1 : G) t : Fin (k + 1) → G))
          ((phi G S k).f.hom.map V b))) = _ from ?_) (hom_act (phi G S k) V g b).symm
    generalize (phi G S k).f.hom.map V b = p
    induction p using Quotient.inductionOn with | _ p
    rfl

/-- `φ` carries the faces of the bar construction to the faces `h ↦ h ∘ δᵢ`. -/
theorem phi_face : ∀ (k : ℕ) (i : Fin (k + 1)),
    phi G S (k + 1) ≫ pre (Fin.succAbove i) = (gComonad G).barFace (hAlg G S 0) k i ≫ phi G S k :=
  fun k i => match k, i with
  | 0, ⟨0, _⟩ => phi_counit 0
  | k + 1, ⟨0, _⟩ => phi_counit (k + 1)
  | k + 1, ⟨i + 1, h⟩ => algHom_ext fun V x => by
    induction x using Quotient.inductionOn with | _ q
    obtain ⟨g, b⟩ := q
    change ((gComonad G).barObj (hAlg G S 0) (k + 1)).A.obj.space V at b
    have ih : (pre (S := S) (Fin.succAbove ⟨i, by omega⟩)).f.hom.map V
        ((phi G S (k + 1)).f.hom.map V b) = (phi G S k).f.hom.map V
          (((gComonad G).barFace (hAlg G S 0) k ⟨i, by omega⟩).f.hom.map V b) :=
      congrArg (fun F => F.f.hom.map V b) (phi_face k ⟨i, by omega⟩)
    refine (show reFun (fun t : Fin (k + 2) → G => t ∘ Fin.succAbove ⟨i + 1, h⟩)
        (reFun (fun t i => g * t i) (reFun (fun t => (Fin.cons (1 : G) t : Fin (k + 2) → G))
          ((phi G S (k + 1)).f.hom.map V b))) =
        reFun (fun t i => g * t i) (reFun (fun t => (Fin.cons (1 : G) t : Fin (k + 1) → G))
          ((phi G S k).f.hom.map V
            (((gComonad G).barFace (hAlg G S 0) k ⟨i, by omega⟩).f.hom.map V b))) from ?_)
    rw [← ih]
    generalize (phi G S (k + 1)).f.hom.map V b = p
    induction p using Quotient.inductionOn with | _ p
    change smk _ p.2 = smk _ p.2
    congr 1
    funext l
    rw [show (⟨i + 1, h⟩ : Fin (k + 2)) = Fin.succ ⟨i, by omega⟩ from rfl]
    induction l using Fin.cases with
    | zero => simp
    | succ l => simp only [Function.comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ]
  | 0, ⟨_ + 1, h⟩ => absurd h (by omega)

/-- `φ` carries the comultiplication `δ = s₀` to the degeneracy `h ↦ h ∘ σ₀`. -/
theorem phi_comul (k : ℕ) :
    phi G S (k + 1) ≫ pre (Fin.predAbove 0) =
      (gComonad G).δ.app ((gComonad G).barObj (hAlg G S 0) k) ≫ phi G S (k + 2) :=
  algHom_ext fun V x => by
    induction x using Quotient.inductionOn with | _ q
    obtain ⟨g, b⟩ := q
    change ((gComonad G).barObj (hAlg G S 0) k).A.obj.space V at b
    refine (show reFun (fun t : Fin (k + 1) → G => t ∘ Fin.predAbove 0)
        (reFun (fun t i => g * t i) (reFun (fun t => (Fin.cons (1 : G) t : Fin (k + 1) → G))
          ((phi G S k).f.hom.map V b))) =
        reFun (fun t i => g * t i) (reFun (fun t => (Fin.cons (1 : G) t : Fin (k + 2) → G))
          (reFun (fun t i => (1 : G) * t i)
            (reFun (fun t => (Fin.cons (1 : G) t : Fin (k + 1) → G))
              ((phi G S k).f.hom.map V b)))) from ?_)
    generalize (phi G S k).f.hom.map V b = p
    induction p using Quotient.inductionOn with | _ p
    change smk _ p.2 = smk _ p.2
    congr 1
    funext l
    induction l using Fin.cases with
    | zero => simp
    | succ l => simp [Fin.predAbove_zero_succ]

/-- `φ` carries the degeneracies of the bar construction to `h ↦ h ∘ σⱼ`. -/
theorem phi_degeneracy : ∀ (k : ℕ) (j : Fin (k + 1)),
    phi G S (k + 1) ≫ pre (Fin.predAbove j) =
      (gComonad G).barDegeneracy (hAlg G S 0) k j ≫ phi G S (k + 2) :=
  fun k j => match k, j with
  | 0, ⟨0, _⟩ => phi_comul 0
  | k + 1, ⟨0, _⟩ => phi_comul (k + 1)
  | k + 1, ⟨j + 1, h⟩ => algHom_ext fun V x => by
    induction x using Quotient.inductionOn with | _ q
    obtain ⟨g, b⟩ := q
    change ((gComonad G).barObj (hAlg G S 0) (k + 1)).A.obj.space V at b
    have ih : (pre (S := S) (Fin.predAbove ⟨j, by omega⟩)).f.hom.map V
        ((phi G S (k + 1)).f.hom.map V b) = (phi G S (k + 2)).f.hom.map V
          (((gComonad G).barDegeneracy (hAlg G S 0) k ⟨j, by omega⟩).f.hom.map V b) :=
      congrArg (fun F => F.f.hom.map V b) (phi_degeneracy k ⟨j, by omega⟩)
    refine (show reFun (fun t : Fin (k + 2) → G => t ∘ Fin.predAbove ⟨j + 1, h⟩)
        (reFun (fun t i => g * t i) (reFun (fun t => (Fin.cons (1 : G) t : Fin (k + 2) → G))
          ((phi G S (k + 1)).f.hom.map V b))) =
        reFun (fun t i => g * t i) (reFun (fun t => (Fin.cons (1 : G) t : Fin (k + 3) → G))
          ((phi G S (k + 2)).f.hom.map V
            (((gComonad G).barDegeneracy (hAlg G S 0) k ⟨j, by omega⟩).f.hom.map V b))) from ?_)
    rw [← ih]
    generalize (phi G S (k + 1)).f.hom.map V b = p
    induction p using Quotient.inductionOn with | _ p
    change smk _ p.2 = smk _ p.2
    congr 1
    funext l
    rw [show (⟨j + 1, h⟩ : Fin (k + 2)) = Fin.succ ⟨j, by omega⟩ from rfl]
    induction l using Fin.cases with
    | zero => simp
    | succ l => simp only [Function.comp_apply, Fin.succ_predAbove_succ, Fin.cons_succ]
  | 0, ⟨_ + 1, h⟩ => absurd h (by omega)

/-- Every `φₖ` is an isomorphism: its inverse sends `h ∧ x` to `h₀ ∧ φₖ₋₁⁻¹((h₀⁻¹ hᵢ₊₁)ᵢ ∧ x)`. -/
theorem isIso_phi (k : ℕ) : IsIso (phi G S k) := by
  induction k with
  | zero => exact inferInstanceAs (IsIso (𝟙 _))
  | succ k ih =>
    let ι : ∀ V, C((hAlg G S k).A.obj.space V,
        ((gComonad G).barObj (hAlg G S 0) k).A.obj.space V) :=
      fun V => (inv (phi G S k)).f.hom.map V
    have hl : ∀ V b, ι V ((phi G S k).f.hom.map V b) = b := fun V b =>
      congrArg (fun F => F.f.hom.map V b) (IsIso.hom_inv_id (phi G S k))
    have hr : ∀ V p, (phi G S k).f.hom.map V (ι V p) = p := fun V p =>
      congrArg (fun F => F.f.hom.map V p) (IsIso.inv_hom_id (phi G S k))
    have hbase : ∀ V (x : Fin k → G), ι V (smk x (S.obj.base V)) =
        ((gComonad G).barObj (hAlg G S 0) k).A.obj.base V := fun V x =>
      (congrArg (ι V) (smk_base x 1)).trans ((inv (phi G S k)).f.hom.map_base V)
    let f : ∀ V, (Fin (k + 1) → G) × S.obj.space V →
        ((gComonad G).barObj (hAlg G S 0) (k + 1)).A.obj.space V := fun V q =>
      smk (q.1 0) (ι V (smk (fun i => (q.1 0)⁻¹ * q.1 i.succ) q.2))
    have hf : ∀ V a b, smashSetoid (Fin (k + 1) → G) (S.obj.base V) a b → f V a = f V b :=
      fun V a b (h : a = b ∨ (a.2 = _ ∧ b.2 = _)) => h.elim (fun e => by rw [e]) fun e => by
        change smk (a.1 0) (ι V (smk _ a.2)) = smk (b.1 0) (ι V (smk _ b.2))
        rw [e.1, e.2, hbase, hbase]
        exact smk_base _ _
    refine isIso_of_inverse _ (fun V => Quotient.lift (s := smashSetoid _ _) (f V) (hf V))
      (fun V => continuous_lift (f V) (fun h => by
        change Continuous fun y => (smk (h 0) (ι V (smk (fun i => (h 0)⁻¹ * h i.succ) y)) :
          ((gComonad G).barObj (hAlg G S 0) (k + 1)).A.obj.space V)
        exact (continuous_smk_right _).comp ((ι V).continuous.comp (continuous_smk_right _))) _)
      (fun V x => ?_) (fun V y => ?_)
    · induction x using Quotient.inductionOn with | _ q
      obtain ⟨g, b⟩ := q
      change ((gComonad G).barObj (hAlg G S 0) k).A.obj.space V at b
      refine (show Quotient.lift (s := smashSetoid _ _) (f V) (hf V)
          (reFun (fun t i => g * t i) (reFun (fun t => (Fin.cons (1 : G) t : Fin (k + 1) → G))
            ((phi G S k).f.hom.map V b))) = smk g b from ?_)
      conv_rhs => rw [← hl V b]
      generalize (phi G S k).f.hom.map V b = p
      induction p using Quotient.inductionOn with | _ p
      change smk (g * 1) (ι V (smk (fun i => (g * 1)⁻¹ * (g * p.1 i)) p.2)) = smk g (ι V ⟦p⟧)
      simp only [mul_one, inv_mul_cancel_left]
    · induction y using Quotient.inductionOn with | _ q
      refine (show reFun (fun t i => q.1 0 * t i)
          (reFun (fun t => (Fin.cons (1 : G) t : Fin (k + 1) → G))
            ((phi G S k).f.hom.map V (ι V (smk (fun i => (q.1 0)⁻¹ * q.1 i.succ) q.2 :
              (hAlg G S k).A.obj.space V)))) =
          smk q.1 q.2 from ?_)
      rw [show (phi G S k).f.hom.map V (ι V (smk (fun i => (q.1 0)⁻¹ * q.1 i.succ) q.2 :
          (hAlg G S k).A.obj.space V)) = smk (fun i => (q.1 0)⁻¹ * q.1 i.succ) q.2 from hr V _]
      change smk _ q.2 = smk q.1 q.2
      congr 1
      funext l
      induction l using Fin.cases with
      | zero => simp
      | succ l => simp

variable (G S)

/-- The homogeneous bar construction: the simplicial `gTriple G`-algebra `[n] ↦ (Gⁿ⁺¹)₊ ∧ S`,
`θ` acting by `h ↦ h ∘ θ`, augmented to `(G⁰)₊ ∧ S ≅ S`. -/
def hAugmented : SimplicialObject.Augmented (gTriple G).toMonad.Algebra where
  left :=
    { obj n := hAlg G S (n.unop.len + 1)
      map θ := pre θ.unop.toOrderHom
      map_id _ := algHom_ext fun V x => by
        induction x using Quotient.inductionOn with | _ q
        rfl
      map_comp _ _ := algHom_ext fun V x => by
        induction x using Quotient.inductionOn with | _ q
        rfl }
  right := hAlg G S 0
  hom :=
    { app n := pre (Fin.elim0 : Fin 0 → Fin (n.unop.len + 1))
      naturality _ _ _ := algHom_ext fun V x => by
        induction x using Quotient.inductionOn with | _ q
        change smk _ q.2 = smk _ q.2
        exact congrArg (fun h => smk h q.2) (Subsingleton.elim _ _) }

/-- The cotriple resolution `C_G^{•+1}X → X` of `X = (G⁰)₊ ∧ S`, the spectrum `S` with the
trivial `G`-action, in homogeneous coordinates: `Bₙ = (Gⁿ⁺¹)₊ ∧ S ≅ C_Gⁿ⁺¹X` by `φₙ₊₁`. -/
def hResolution : (gTriple G).CotripleResolution (hAlg G S 0) :=
  have := isIso_phi (G := G) (S := S)
  { toAugmented := hAugmented G S
    iso n := (asIso (phi G S (n + 1))).symm
    isoRight := Iso.refl _
    δ_eq n i := by
      change pre (Fin.succAbove i) = inv (phi G S (n + 2)) ≫ _ ≫ phi G S (n + 1)
      rw [← phi_face, IsIso.inv_hom_id_assoc]
    σ_eq n i := by
      change pre (Fin.predAbove i) = inv (phi G S (n + 1)) ≫ _ ≫ phi G S (n + 2)
      rw [← phi_degeneracy, IsIso.inv_hom_id_assoc]
    hom_eq := by
      change pre Fin.elim0 = inv (phi G S 1) ≫ _ ≫ 𝟙 _
      rw [IsIso.eq_inv_comp]
      exact (congrArg (fun r => phi G S 1 ≫ pre r) (Subsingleton.elim _ _)).trans
        (phi_face 0 0) }

end FixedPoints

section Model2

open CoordinateFree OnePoint

/-- The cyclic group `C₂ = ℤ/2`, written multiplicatively, with the discrete topology. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

instance : TopologicalSpace C2 := ⊥

instance : DiscreteTopology C2 := ⟨rfl⟩

/-- The sphere spectrum `S⁰ = {false, true}` (based at `false`) over `ℝ⁰`. -/
def sphereZero : Spectrum.{0, 0} univR0 := constSpec Bool false

/-- The spectrum of `S²` (based at the north pole) over `ℝ⁰`. -/
def sphereTwo : Spectrum.{0, 0} univR0 := constSpec sphere2 northPole

/-- The south pole `(0, 0, -1)` of `S²`. -/
def southPole : sphere2 :=
  ⟨EuclideanSpace.single 2 (-1), by simp⟩

/-- The map `S⁰ → S²`, `true ↦` the south pole. -/
def poleMapPre : sphereZero.obj ⟶ sphereTwo.obj where
  map _ := ⟨fun b : Bool => cond b southPole northPole, by
    change Continuous fun b : Bool => cond b southPole northPole
    exact continuous_of_discreteTopology⟩
  map_base _ := rfl
  map_structureMap _ _ _ p := by
    obtain ⟨b, a⟩ := p
    induction a using OnePoint.rec <;> rfl

/-- The `C₂`-equivariant map `f : S⁰ → S²` of trivial `C₂`-spectra, as a map of
`gTriple C₂`-algebras `(C₂⁰)₊ ∧ S⁰ ⟶ (C₂⁰)₊ ∧ S²`. -/
def poleMap : hAlg C2 sphereZero 0 ⟶ hAlg C2 sphereTwo 0 where
  f := ObjectProperty.homMk (smashPreMap (G := Fin 0 → C2) poleMapPre)
  h := ObjectProperty.hom_ext _ (preHom_ext fun V x => by
    induction x using Quotient.inductionOn with | _ q
    obtain ⟨g, r⟩ := q
    induction r using Quotient.inductionOn with | _ r
    rfl)

end Model2

end HT.Witnesses.AlgebraicTopology.Chromatic.HopkinsMiller

import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Wedge.Basic

/-!
# Maps out of a free algebra over an operad

The points `θ(c; η x)`, for points `x` of a spectrum `X`, generate the free `C`-algebra `TX`. So
maps of spectra out of `TX` are equal when they are equal on these points. In the same way the
points `(c; x)` generate the wedge of the powers of `X`.

## Main results

* `ComplementaryLemmas.Wedge.span_freeAlgebra`, `ComplementaryLemmas.Wedge.span_wedge`
* `ComplementaryLemmas.Wedge.freeAlgebra_hom_ext`
* `ComplementaryLemmas.Wedge.eq_of_unit`: the same for functions of several points of the wedge.
-/

universe u v v' w

open CategoryTheory CoordinateFree
open ComplementaryLemmas.LevelPoint (IsMulti Span spanSpectrum)
open CoordinateFree.IndexingSet (imageLevel)
open FoundationalLemmas.SphereLSpectrum (allLevels)

noncomputable section

namespace ComplementaryLemmas.Wedge

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

section Action

variable {C : OperadOverL.{u, w} U} {X : Spectrum.{u, v} (allLevels U)}

/-- `θ(c(d₁, …, dₖ); p) = θ(c; θ(d₁; p₁), …, θ(dₖ; pₖ))`. -/
theorem onPoints_comp (a : C.Action X) {k : ℕ} (js : Fin k → ℕ) (c : C.ops k)
    (d : ∀ i, C.ops (js i)) (p : Fin (∑ i, js i) → LevelPoint X.obj) :
    (a.family _).onPoints (C.comp js c d) p = (a.family k).onPoints c fun i =>
      (a.family (js i)).onPoints (d i) fun l => p (finSigmaFinEquiv ⟨i, l⟩) := by
  have h := LevelPoint.mapIsometry_comp (C.aug_comp js c d) fun m => (p m).1
  rw [SmashFamily.onPoints_eq _ _ _ (congrArg Subtype.val h).symm]
  exact congrArg (Sigma.mk _) (a.map_comp js c d _ _ _ (fun _ => rfl) rfl _ _)

/-- The points that points generate are closed under the operations of a `C`-algebra when the
operations on the given points are generated. -/
theorem span_action (a : C.Action X) {B : LevelPoint X.obj → Prop}
    (hB : ∀ {n : ℕ} (c : C.ops n) (p : Fin n → LevelPoint X.obj), (∀ i, B (p i)) →
      Span B ((a.family n).onPoints c p)) {n : ℕ} (c : C.ops n) (V : Fin n → _) (W hW)
    (x : ∀ i, X.obj.space (V i)) (hx : ∀ i, Span B ⟨V i, x i⟩) :
    Span B ⟨W, (a.family n).map c V W hW x⟩ := by
  obtain rfl : W = imageLevel (C.aug n c) V := Subtype.ext hW
  exact ((a.family n).isMulti_onPoints c).span (B := fun _ => B) (hB c)
    (p := fun i => ⟨V i, x i⟩) hx

/-- The structure of a `C`-algebra on the generated points. -/
def spanAction (a : C.Action X) {B : LevelPoint X.obj → Prop}
    (hB : ∀ {n : ℕ} (c : C.ops n) (p : Fin n → LevelPoint X.obj), (∀ i, B (p i)) →
      Span B ((a.family n).onPoints c p)) : C.Action (spanSpectrum B) where
  family n :=
    { map := fun c V W hW x => ⟨(a.family n).map c V W hW fun i => (x i).1,
        span_action a hB c V W hW _ fun i => (x i).2⟩
      map_base := fun c V W hW x i hx => Subtype.ext
        ((a.family n).map_base c V W hW _ i (congrArg Subtype.val hx))
      map_structureMap := fun c V V' hV W W' hW hW' h x b b' hb => Subtype.ext
        ((a.family n).map_structureMap c V V' hV W W' hW hW' h (fun i => (x i).1) b b' hb)
      continuous_map := fun P _ _ _ c V W hW x => continuous_induced_rng.2 <| by
        refine ((a.family n).continuous_map P c V W hW ⟨fun p i => (x p i).1, continuous_pi fun i =>
          continuous_subtype_val.comp ((continuous_apply i).comp x.continuous)⟩).congr fun q => ?_
        induction q using OnePoint.rec <;> rfl }
  map_act c σ V W hW hW' x := Subtype.ext (a.map_act c σ V W hW hW' fun i => (x i).1)
  map_one V hV x := Subtype.ext (a.map_one V hV x.1)
  map_comp js c d V V' W hV hW hW' x := Subtype.ext
    (a.map_comp js c d V V' W hV hW hW' fun i => (x i).1)

end Action

section FreeAlgebra

variable {C : OperadOverL.{u, w} U} (T : OperadMonad.{u, v, w} C)
  {X : Spectrum.{u, v} (allLevels U)}

variable (X) in
/-- The points `θ(c; η x)` of the free `C`-algebra. -/
def IsProduct (p : LevelPoint (T.toMonad.obj X).obj) : Prop :=
  ∃ (n : ℕ) (c : C.ops n) (x : Fin n → LevelPoint X.obj),
    p = ((T.action X).family n).onPoints c fun i => LevelPoint.map (T.toMonad.η.app X).hom (x i)

theorem isProduct_onPoints {n : ℕ} (c : C.ops n) {p : Fin n → LevelPoint (T.toMonad.obj X).obj}
    (hp : ∀ i, IsProduct T X (p i)) : IsProduct T X (((T.action X).family n).onPoints c p) := by
  choose js d x hx using hp
  refine ⟨_, C.comp js c d, fun m => x (finSigmaFinEquiv.symm m).1 (finSigmaFinEquiv.symm m).2, ?_⟩
  rw [onPoints_comp]
  refine congrArg (SmashFamily.onPoints _ c) (funext fun i => (hx i).trans ?_)
  exact congrArg (SmashFamily.onPoints _ (d i)) (funext fun l => congrArg
    (fun s : Σ i, Fin (js i) => LevelPoint.map (T.toMonad.η.app X).hom (x s.1 s.2))
      (finSigmaFinEquiv.symm_apply_apply ⟨i, l⟩).symm)

theorem isProduct_map (x : LevelPoint X.obj) :
    IsProduct T X (LevelPoint.map (T.toMonad.η.app X).hom x) := by
  refine ⟨1, C.one, fun _ => x, Eq.symm ?_⟩
  have h := SmashFamily.level_one C x.1
  refine (SmashFamily.onPoints_eq _ C.one (fun _ => LevelPoint.map (T.toMonad.η.app X).hom x)
    h).trans (congrArg (Sigma.mk x.1) ((T.action X).map_one x.1 h _))

/-- The points `θ(c; η x)` generate the free `C`-algebra. -/
theorem span_freeAlgebra (p : LevelPoint (T.toMonad.obj X).obj) : Span (IsProduct T X) p := by
  let A := spanAction (T.action X) (B := IsProduct T X) fun c p hp =>
    .of (isProduct_onPoints T c hp)
  let f : X ⟶ spanSpectrum (IsProduct T X) := ObjectProperty.homMk
    ⟨fun V => ⟨fun x => ⟨_, .of (isProduct_map T ⟨V, x⟩)⟩,
        ((T.toMonad.η.app X).hom.map V).continuous.subtype_mk _⟩,
      fun V => Subtype.ext ((T.toMonad.η.app X).hom.map_base V),
      fun V W h p => Subtype.ext ((T.toMonad.η.app X).hom.map_structureMap V W h p)⟩
  obtain ⟨φ, ⟨hφ, hφη⟩, -⟩ := T.universal A f
  refine LevelPoint.span_of_section (f := φ) ?_ p
  exact (T.universal (T.action X) (T.toMonad.η.app X)).unique
    ⟨fun c V W hW x => congrArg Subtype.val (hφ c V W hW x),
      congrArg (fun g : X ⟶ _ => g ≫ LevelPoint.spanIncl _) hφη⟩
    ⟨fun _ _ _ _ _ => rfl, Category.comp_id _⟩

/-- Maps of spectra out of the free `C`-algebra on `X` are equal when they are equal on the points
`θ(c; η x)`. -/
theorem freeAlgebra_hom_ext {Y : Spectrum.{u, v} (allLevels U)} {φ ψ : T.toMonad.obj X ⟶ Y}
    (h : ∀ {n : ℕ} (c : C.ops n) (V : Fin n → allLevels U) W hW (x : ∀ i, X.obj.space (V i)),
      φ.hom.map W (((T.action X).family n).map c V W hW fun i =>
          (T.toMonad.η.app X).hom.map (V i) (x i)) =
        ψ.hom.map W (((T.action X).family n).map c V W hW fun i =>
          (T.toMonad.η.app X).hom.map (V i) (x i))) : φ = ψ :=
  LevelPoint.hom_ext_of_span (span_freeAlgebra T) fun p hp => by
    obtain ⟨n, c, x, rfl⟩ := hp
    exact h c _ _ rfl fun i => (x i).2

end FreeAlgebra

section Wedge

variable {C : OperadOverL.{u, u} U} {X : Spectrum.{u, u} (allLevels U)}

variable (C X) in
/-- The points `(c; x₁, …, xₙ)` of the wedge of the powers of `X`. -/
def IsUnit (p : LevelPoint (wedge C X).obj) : Prop :=
  ∃ (n : ℕ) (c : C.ops n) (x : Fin n → LevelPoint X.obj), p = (unit C X n).onPoints c x

/-- The points `(c; x₁, …, xₙ)` generate the wedge of the powers of `X`. -/
theorem span_wedge (p : LevelPoint (wedge C X).obj) : Span (IsUnit C X) p := by
  obtain ⟨V, z, t, ht⟩ := p
  suffices key : ∀ hz, Span (IsUnit C X) ⟨V, ⟨z, hz⟩⟩ from key _
  induction ht with
  | @gen W g =>
    intro hz
    obtain ⟨⟨n, c, V, x⟩, hW⟩ := g
    refine .of ⟨n, c, fun i => ⟨V i, x i⟩, ?_⟩
    exact ((unit C X n).onPoints_eq c (fun i => ⟨V i, x i⟩) hW).symm
  | base V => exact fun _ => .base V
  | @push V W h t z ht a ih => exact fun _ => (ih ⟨t, ht⟩).structureMap h a
  | @lift V W h f z hf ih => exact fun _ => .of_structureMap h fun a => ih a ⟨_, hf a⟩

/-- Functions of several points of the wedge along one linear isometry are equal when they are equal
on the points `(c; x₁, …, xₙ)`. -/
theorem eq_of_unit {k : ℕ} {ξ : PiLp 2 (fun _ : Fin k => U) →ₗᵢ[ℝ] U}
    {Y : Spectrum.{u, v'} (allLevels U)}
    {F G : (Fin k → LevelPoint (wedge C X).obj) → LevelPoint Y.obj} (hF : IsMulti ξ F)
    (hG : IsMulti ξ G) (h : ∀ (n : Fin k → ℕ) (c : ∀ i, C.ops (n i))
      (x : ∀ i, Fin (n i) → LevelPoint X.obj), F (fun i => (unit C X (n i)).onPoints (c i) (x i)) =
        G fun i => (unit C X (n i)).onPoints (c i) (x i)) : F = G := by
  refine funext fun p => hF.eq_of_span hG (B := fun _ => IsUnit C X) (fun p hp => ?_)
    fun i => span_wedge (p i)
  choose n c x hx using hp
  rw [funext hx]
  exact h n c x

end Wedge

end ComplementaryLemmas.Wedge

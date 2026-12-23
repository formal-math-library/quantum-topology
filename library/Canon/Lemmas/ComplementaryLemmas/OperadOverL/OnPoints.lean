import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadOverL
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.LevelPoint

/-!
# Maps `T ⋉ (X₁ ∧ ⋯ ∧ Xₙ) → Y` as functions of points

For a space `T` over `ℒ(n)` the maps of spectra `T ⋉ (X₁ ∧ ⋯ ∧ Xₙ) → Y` are families of functions
of `n` points along the isometries of the points of `T`, with a condition of continuity. An operad
over `ℒ` acts on a spectrum when its laws hold for these functions.

## Main definitions

* `ComplementaryLemmas.SmashFamily.onPoints`: the functions of points.
* `ComplementaryLemmas.SmashFamily.ofPoints`: the map given by functions of points.
* `ComplementaryLemmas.SmashFamily.action`: the structure of a `C`-algebra from its laws on points.
-/

universe u v w

open CoordinateFree
open ComplementaryLemmas.FunctionSpectrum (imageLevel_mono apply_mem_imageLevel mem_piLevel)
open ComplementaryLemmas.LevelPoint (IsMulti)
open CoordinateFree.IndexingSet (imageLevel)
open FoundationalLemmas.SphereLSpectrum (allLevels)
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas.SmashFamily

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

section Family

variable {T : Type w} [TopologicalSpace T] {n : ℕ}
  {ξ : C(T, LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U)}
  {X : Fin n → Prespectrum.{u, v} (allLevels U)} {Y : Prespectrum.{u, v} (allLevels U)}

/-- The function of `n` points that a map `T ⋉ (X₁ ∧ ⋯ ∧ Xₙ) → Y` gives at `t`. -/
def onPoints (θ : SmashFamily ξ X Y) (t : T) (p : ∀ i, LevelPoint (X i)) : LevelPoint Y :=
  ⟨imageLevel (ξ t) fun i => (p i).1, θ.map t _ _ rfl fun i => (p i).2⟩

theorem isMulti_onPoints (θ : SmashFamily ξ X Y) (t : T) :
    IsMulti (ξ t).toLinearIsometry (θ.onPoints t) where
  level _ := rfl
  base p i hi := θ.map_base t _ _ rfl _ i hi
  shift p a q h := by
    choose h₁ h₂ h₃ using h
    refine ⟨imageLevel_mono (ξ t) h₁, apply_mem_imageLevel (ξ t) h₂, ?_⟩
    exact (θ.map_structureMap t (fun i => (p i).1) (fun i => (q i).1) h₁ _ _ rfl rfl _
      (fun i => (p i).2) (fun i => ⟨a i, h₂ i⟩) _ rfl).symm.trans
        (congrArg (θ.map t _ _ rfl) (funext h₃))

theorem onPoints_eq (θ : SmashFamily ξ X Y) (t : T) (p : ∀ i, LevelPoint (X i)) {W}
    (hW : W.1 = (imageLevel (ξ t) fun i => (p i).1).1) :
    θ.onPoints t p = ⟨W, θ.map t _ W hW fun i => (p i).2⟩ := by
  obtain rfl : W = imageLevel (ξ t) fun i => (p i).1 := Subtype.ext hW
  rfl

/-- The value at points, from that on points with levels. -/
theorem map_eq_of_onPoints (θ : SmashFamily ξ X Y) {t V W} (hW : W.1 = (imageLevel (ξ t) V).1)
    {x : ∀ i, (X i).space (V i)} {y : Y.space W} (h : θ.onPoints t (fun i => ⟨V i, x i⟩) = ⟨W, y⟩) :
    θ.map t V W hW x = y :=
  sigma_mk_injective ((θ.onPoints_eq t (fun i => ⟨V i, x i⟩) hW).symm.trans h)

variable {F : T → (∀ i, LevelPoint (X i)) → LevelPoint Y}
  (hF : ∀ t, IsMulti (ξ t).toLinearIsometry (F t))
  (hc : ∀ (P : Type (max v w)) [TopologicalSpace P] [CompactSpace P] [T2Space P] (t : C(P, T))
    (V : Fin n → allLevels U) (W : allLevels U) (hW : ∀ p, (imageLevel (ξ (t p)) V).1 ≤ W.1)
    (x : C(P, ∀ i, (X i).space (V i))) (y : ∀ p, Y.space (imageLevel (ξ (t p)) V)),
    (∀ p, F (t p) (fun i => ⟨V i, x p i⟩) = ⟨_, y p⟩) →
      Continuous fun q : OnePoint {p : P × W.1 // (p.2 : U) ∈ (imageLevel (ξ (t p.1)) V).1ᗮ} =>
        q.elim (Y.base W) fun p => Y.structureMap _ W (hW p.1.1)
          (y p.1.1, OnePoint.some ⟨p.1.2, p.1.2.2, p.2⟩))

/-- The map `T ⋉ (X₁ ∧ ⋯ ∧ Xₙ) → Y` given by functions of points. -/
def ofPoints : SmashFamily ξ X Y where
  map t V W hW x := ((hF t).exists_mk hW x).choose
  map_base t V W hW x i hi := by
    have := (hF t).base (fun i => ⟨V i, x i⟩) i hi
    rwa [((hF t).exists_mk hW x).choose_spec] at this
  map_structureMap t V V' hV W W' hW hW' h x a b hb := by
    have := (hF t).shift (fun i => ⟨V i, x i⟩) (fun i => (a i : U))
      (fun i => ⟨V' i, (X i).structureMap _ _ (hV i) (x i, OnePoint.some (a i))⟩)
      fun i => ⟨hV i, (a i).2, rfl⟩
    rw [((hF t).exists_mk hW x).choose_spec, ((hF t).exists_mk hW' _).choose_spec] at this
    obtain ⟨_, _, e⟩ := this
    exact e.symm.trans (congrArg (fun e => Y.structureMap W W' h (_, OnePoint.some e))
      (Subtype.ext hb.symm))
  continuous_map P _ _ _ t V W hW x :=
    hc P t V W hW x _ fun p => ((hF (t p)).exists_mk rfl (x p)).choose_spec

theorem onPoints_ofPoints (t : T) : (ofPoints hF hc).onPoints t = F t :=
  funext fun p => ((hF t).exists_mk rfl fun i => (p i).2).choose_spec.symm

end Family

section Operad

variable (C : OperadOverL.{u, w} U)

theorem aug_act_apply {n : ℕ} (c : C.ops n) (σ : Equiv.Perm (Fin n))
    (a : PiLp 2 fun _ : Fin n => U) : C.aug n (C.act c σ) (toLp 2 fun i => a (σ i)) =
      C.aug n c a := by
  rw [C.aug_act]
  exact congrArg (C.aug n c) (PiLp.ext fun i => congrArg a (σ.apply_symm_apply i))

/-- The unit of `C` takes every level to itself. -/
theorem level_one (V : allLevels U) : V.1 = (imageLevel (C.aug 1 C.one) fun _ => V).1 := by
  refine le_antisymm (fun x hx => ⟨toLp 2 fun _ => x, mem_piLevel.2 fun _ => hx, C.aug_one _⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (C.aug_one y).symm ▸ mem_piLevel.1 hy 0

theorem isMulti_one {X : Prespectrum.{u, v} (allLevels U)} :
    IsMulti (C.aug 1 C.one).toLinearIsometry
      fun p : Fin 1 → LevelPoint X => (p 0 : LevelPoint X) where
  level p := Subtype.ext <| (level_one C (p 0).1).trans <|
    congrArg (fun V => (imageLevel (C.aug 1 C.one) V).1) (funext fun i => by
      rw [Subsingleton.elim i 0])
  base p i hi := Subsingleton.elim i 0 ▸ hi
  shift p a q h := (C.aug_one (toLp 2 a)).symm ▸ h 0

end Operad

/-- The structure of a `C`-algebra from its laws on points. -/
def action {C : OperadOverL.{u, w} U} {X : Spectrum.{u, v} (allLevels U)}
    (θ : ∀ n, SmashFamily (C.aug n) (fun _ => X.obj) X.obj)
    (act : ∀ {n : ℕ} (c : C.ops n) (σ : Equiv.Perm (Fin n)) (p : Fin n → LevelPoint X.obj),
      (θ n).onPoints (C.act c σ) (fun i => p (σ i)) = (θ n).onPoints c p)
    (one : ∀ p : LevelPoint X.obj, (θ 1).onPoints C.one (fun _ => p) = p)
    (comp : ∀ {k : ℕ} (js : Fin k → ℕ) (c : C.ops k) (d : ∀ i, C.ops (js i))
      (p : Fin (∑ i, js i) → LevelPoint X.obj), (θ _).onPoints (C.comp js c d) p =
        (θ k).onPoints c fun i => (θ (js i)).onPoints (d i) fun l => p (finSigmaFinEquiv ⟨i, l⟩)) :
    C.Action X where
  family := θ
  map_act {n} c σ V W hW hW' x := (θ n).map_eq_of_onPoints hW' <|
    (act c σ fun i => ⟨V i, x i⟩).trans ((θ n).onPoints_eq c (fun i => ⟨V i, x i⟩) hW)
  map_one V hV x := (θ 1).map_eq_of_onPoints hV (one ⟨V, x⟩)
  map_comp {k} js c d V V' W hV hW hW' x := (θ _).map_eq_of_onPoints hW' <| by
    refine (comp js c d fun m => ⟨V m, x m⟩).trans (Eq.trans ?_
      ((θ k).onPoints_eq c (fun i => ⟨V' i, (θ (js i)).map (d i) _ (V' i) (hV i) _⟩) hW))
    exact congrArg ((θ k).onPoints c) (funext fun i => (θ (js i)).onPoints_eq (d i)
      (fun l => ⟨V (finSigmaFinEquiv ⟨i, l⟩), x (finSigmaFinEquiv ⟨i, l⟩)⟩) (hV i))

end ComplementaryLemmas.SmashFamily

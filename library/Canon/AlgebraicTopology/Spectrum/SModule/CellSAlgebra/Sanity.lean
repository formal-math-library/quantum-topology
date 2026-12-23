import Canon.AlgebraicTopology.Spectrum.SModule.CellModule.Sanity
import Canon.AlgebraicTopology.Spectrum.SModule.CellSAlgebra
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Tests for cell S-algebras

* `isCellSAlgebra_of_isInitial`: the initial S-algebra is a cell S-algebra, without cells.
* `isCellSAlgebra_of_rounds`: finitely many rounds of cells give a cell S-algebra.
* `isCellSAlgebra_of_isPushout`: in particular one cell of any dimension does.
* `isInitialSphereAlgebra`: in based sets the sphere is the initial S-algebra.
* `not_isCellSAlgebra_pointAlgebra`: in based sets the algebra with one point is no cell S-algebra.
-/

noncomputable section

namespace CellSAlgebraSanity

open CategoryTheory Limits HomotopicalAlgebra CoordinateFree LSmashStructure.SAlgebra

namespace CellRounds

universe w t v u

variable {C : Type u} [Category.{v} C] {α : Type t} {A B : α → C} {g : ∀ a, A a ⟶ B a}

/-- The maps which attach one round of cells. -/
private def rounds (g : ∀ a, A a ⟶ B a) : MorphismProperty C :=
  fun _ _ f => Nonempty (AttachCells.{w} g f)

/-- A pushout of one cell attaches a round of cells. -/
private def attachOne (a : α) {X Y : C} {b : A a ⟶ X} {i : X ⟶ Y} {c : B a ⟶ Y}
    (h : IsPushout b (g a) i c) : AttachCells.{w} g i where
  ι := PUnit
  π := fun _ => a
  cofan₁ := Cofan.mk (A a) (fun _ => 𝟙 (A a))
  cofan₂ := Cofan.mk (B a) (fun _ => 𝟙 (B a))
  isColimit₁ := Cofan.IsColimit.mk _ (fun s => s.inj PUnit.unit) (fun _ _ => Category.id_comp _)
    (fun _ m hm => (Category.id_comp m).symm.trans (hm PUnit.unit))
  isColimit₂ := Cofan.IsColimit.mk _ (fun s => s.inj PUnit.unit) (fun _ _ => Category.id_comp _)
    (fun _ m hm => (Category.id_comp m).symm.trans (hm PUnit.unit))
  m := g a
  hm := fun _ => (Category.id_comp _).trans (Category.comp_id _).symm
  g₁ := b
  g₂ := c
  isPushout := h

/-- The identity attaches no cells. -/
private def attachNone {I : C} (hI : IsInitial I) (Y : C) : AttachCells.{w} g (𝟙 Y) :=
  have h : IsPushout (hI.to Y) (𝟙 I) (𝟙 Y) (hI.to Y) := IsPushout.of_vert_isIso ⟨by simp⟩
  { ι := PEmpty
    π := PEmpty.elim
    cofan₁ := Cofan.mk I (fun i => i.elim)
    cofan₂ := Cofan.mk I (fun i => i.elim)
    isColimit₁ := Cofan.IsColimit.mk _ (fun s => hI.to s.pt) (fun _ i => i.elim)
      (fun _ _ _ => hI.hom_ext _ _)
    isColimit₂ := Cofan.IsColimit.mk _ (fun s => hI.to s.pt) (fun _ i => i.elim)
      (fun _ _ _ => hI.hom_ext _ _)
    m := 𝟙 I
    hm := fun i => i.elim
    g₁ := hI.to Y
    g₂ := hI.to Y
    isPushout := h }

/-- A sequence of objects with one more put before it. -/
private def stage (X : C) (T : ℕ → C) : ℕ → C
  | 0 => X
  | n + 1 => T n

/-- The steps of a sequence with one more put before them. -/
private def step {X : C} {T : ℕ → C} (t₀ : X ⟶ T 0) (t : ∀ n, T n ⟶ T (n + 1)) :
    ∀ n, stage X T n ⟶ stage X T (n + 1)
  | 0 => t₀
  | n + 1 => t n

/-- The legs of a cocone with one more put before them. -/
private def leg {X Y : C} {T : ℕ → C} (f : X ⟶ Y) (i : ∀ n, T n ⟶ Y) : ∀ n, stage X T n ⟶ Y
  | 0 => f
  | n + 1 => i n

/-- A presentation of `f` as the composite of a sequence of rounds of cells. -/
private structure Stages (g : ∀ a, A a ⟶ B a) {X Y : C} (f : X ⟶ Y) where
  T : ℕ → C
  t₀ : X ⟶ T 0
  t : ∀ n, T n ⟶ T (n + 1)
  attach₀ : AttachCells.{w} g t₀
  attach : ∀ n, AttachCells.{w} g (t n)
  ι : ∀ n, T n ⟶ Y
  fac₀ : t₀ ≫ ι 0 = f
  fac : ∀ n, t n ≫ ι (n + 1) = ι n
  desc : ∀ {W : C} (k : ∀ n, T n ⟶ W), (∀ n, t n ≫ k (n + 1) = k n) →
    ∃ d : Y ⟶ W, (∀ n, ι n ≫ d = k n) ∧ ∀ d' : Y ⟶ W, (∀ n, ι n ≫ d' = k n) → d' = d

private def Stages.attachStep {X Y : C} {f : X ⟶ Y} (r : Stages.{w} g f) :
    ∀ n, AttachCells.{w} g (step r.t₀ r.t n)
  | 0 => r.attach₀
  | n + 1 => r.attach n

private theorem Stages.leg_fac {X Y : C} {f : X ⟶ Y} (r : Stages.{w} g f) :
    ∀ n, step r.t₀ r.t n ≫ leg f r.ι (n + 1) = leg f r.ι n
  | 0 => r.fac₀
  | n + 1 => r.fac n

private theorem Stages.exists_desc {X Y : C} {f : X ⟶ Y} (r : Stages.{w} g f) {W : C}
    (k : ∀ n, stage X r.T n ⟶ W) (hk : ∀ n, step r.t₀ r.t n ≫ k (n + 1) = k n) :
    ∃ d : Y ⟶ W, (∀ n, leg f r.ι n ≫ d = k n) ∧
      ∀ d' : Y ⟶ W, (∀ n, leg f r.ι n ≫ d' = k n) → d' = d := by
  obtain ⟨d, hd, hu⟩ := r.desc (fun n => k (n + 1)) fun n => hk (n + 1)
  have h₀ : r.t₀ ≫ r.ι 0 ≫ d = k 0 := by
    rw [hd 0]
    exact hk 0
  rw [← Category.assoc, r.fac₀] at h₀
  refine ⟨d, fun n => ?_, fun d' hd' => hu d' fun n => hd' (n + 1)⟩
  cases n with
  | zero => exact h₀
  | succ n => exact hd n

/-- The identity, without cells. -/
private def Stages.nil {I : C} (hI : IsInitial I) (Y : C) : Stages.{w} g (𝟙 Y) where
  T := fun _ => Y
  t₀ := 𝟙 Y
  t := fun _ => 𝟙 Y
  attach₀ := attachNone hI Y
  attach := fun _ => attachNone hI Y
  ι := fun _ => 𝟙 Y
  fac₀ := Category.id_comp _
  fac := fun _ => Category.id_comp _
  desc := fun k hk => by
    refine ⟨k 0, fun n => ?_, fun d hd => (Category.id_comp d).symm.trans (hd 0)⟩
    induction n with
    | zero => exact Category.id_comp _
    | succ n ih => exact ih.trans ((hk n).symm.trans (Category.id_comp _))

/-- One more round of cells at the beginning. -/
private def Stages.cons {X Y Z : C} {f : X ⟶ Y} {h : Y ⟶ Z} (r : Stages.{w} g h)
    (a : AttachCells.{w} g f) : Stages.{w} g (f ≫ h) where
  T := stage Y r.T
  t₀ := f
  t := step r.t₀ r.t
  attach₀ := a
  attach := r.attachStep
  ι := leg h r.ι
  fac₀ := rfl
  fac := r.leg_fac
  desc := fun k hk => r.exists_desc k hk

/-- The cell complex of a sequence of rounds. -/
private def Stages.complex {X Y : C} {f : X ⟶ Y} (r : Stages.{w} g f) :
    RelativeCellComplex.{w} (fun _ : ℕ => g) f :=
  have hs (s : Cocone (Functor.ofSequence (step r.t₀ r.t))) (n : ℕ) :
      step r.t₀ r.t n ≫ s.ι.app (n + 1) = s.ι.app n := by
    have h := s.w (homOfLE (Nat.le_add_right n 1))
    rw [Functor.ofSequence_map_homOfLE_succ] at h
    exact h
  { F := Functor.ofSequence (step r.t₀ r.t)
    isoBot := Iso.refl X
    isWellOrderContinuous := inferInstance
    incl := NatTrans.ofSequence (fun n => leg f r.ι n) (fun n => by
      rw [Functor.ofSequence_map_homOfLE_succ]
      exact (r.leg_fac n).trans (Category.comp_id _).symm)
    isColimit :=
      { desc := fun s => (r.exists_desc (W := s.pt) (fun n => s.ι.app n) (hs s)).choose
        fac := fun s n =>
          (r.exists_desc (W := s.pt) (fun n => s.ι.app n) (hs s)).choose_spec.1 n
        uniq := fun s m hm =>
          (r.exists_desc (W := s.pt) (fun n => s.ι.app n) (hs s)).choose_spec.2 m hm }
    fac := Category.id_comp f
    attachCells := fun n _ => by
      have a : AttachCells.{w} g ((Functor.ofSequence (step r.t₀ r.t)).map
          (homOfLE (Nat.le_add_right n 1))) := by
        rw [Functor.ofSequence_map_homOfLE_succ]
        exact r.attachStep n
      exact a }

/-- The identity is a cell complex without cells. -/
private def refl (g : ∀ a, A a ⟶ B a) {I : C} (hI : IsInitial I) (Y : C) :
    RelativeCellComplex.{w} (fun _ : ℕ => g) (𝟙 Y) :=
  (Stages.nil hI Y).complex

/-- A composite of finitely many rounds of cells is a cell complex. -/
private theorem nonempty_of_multiplicativeClosure {I : C} (hI : IsInitial I) {X Y : C} {f : X ⟶ Y}
    (hf : (rounds.{w} g).multiplicativeClosure f) :
    Nonempty (RelativeCellComplex.{w} (fun _ : ℕ => g) f) := by
  suffices h : ∀ (Z : C) (k : Y ⟶ Z), Nonempty (Stages.{w} g k) →
      Nonempty (Stages.{w} g (f ≫ k)) by
    have h' := h Y (𝟙 Y) ⟨Stages.nil hI Y⟩
    rw [Category.comp_id] at h'
    obtain ⟨r⟩ := h'
    exact ⟨r.complex⟩
  induction hf with
  | of f hf =>
    rintro Z k ⟨r⟩
    obtain ⟨a⟩ := hf
    exact ⟨r.cons a⟩
  | id x =>
    intro Z k h
    rw [Category.id_comp]
    exact h
  | comp_of f e _ he ih =>
    rintro Z k ⟨r⟩
    obtain ⟨a⟩ := he
    rw [Category.assoc]
    exact ih Z (e ≫ k) ⟨r.cons a⟩

end CellRounds

section General

universe u v

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}

/-- An initial S-algebra is a cell S-algebra. -/
theorem isCellSAlgebra_of_isInitial {X : L.SAlgebra} (hX : IsInitial X) : IsCellSAlgebra X := by
  refine ⟨X, hX, ⟨?_⟩⟩
  rw [hX.hom_ext (hX.to X) (𝟙 X)]
  exact CellRounds.refl _ hX X

/-- Finitely many rounds of cells, from an initial S-algebra, give a cell S-algebra. -/
theorem isCellSAlgebra_of_rounds {X R : L.SAlgebra} (hX : IsInitial X) {f : X ⟶ R}
    (hf : (CellRounds.rounds.{v} (Cell.map (L := L))).multiplicativeClosure f) :
    IsCellSAlgebra R := by
  obtain ⟨c⟩ := CellRounds.nonempty_of_multiplicativeClosure hX hf
  refine ⟨X, hX, ⟨?_⟩⟩
  rwa [hX.hom_ext (hX.to R) f]

/-- One free cell, of any dimension, attached to the initial S-algebra along any map gives a cell
S-algebra. -/
theorem isCellSAlgebra_of_isPushout (a : Cell.{u, v} L) {X Y : L.SAlgebra} (hX : IsInitial X)
    {g : a.source ⟶ X} {i : X ⟶ Y} {c : a.target ⟶ Y} (h : IsPushout g a.map i c) :
    IsCellSAlgebra Y :=
  isCellSAlgebra_of_rounds hX (.of _ ⟨CellRounds.attachOne a h⟩)

end General

section BasedSets

open BasedSetModel CellModuleSanity

/-- The unit of an S-algebra over based sets is a map of S-algebras from the sphere. -/
def ofSphere (A : pointedSmash.SAlgebra) : sphereAlgebra ⟶ A where
  hom := A.unit
  unit_hom := Category.id_comp _
  mul_hom := by
    refine (pointedSmash.unitMap.naturality A.unit).symm.trans ?_
    rw [← A.unit_mul]
    exact ((pointedSmash.smash.map A.unit).naturality_assoc A.unit A.mul)

/-- In based sets the sphere is the initial S-algebra, so it is a cell S-algebra. -/
def isInitialSphereAlgebra : IsInitial sphereAlgebra :=
  IsInitial.ofUniqueHom ofSphere fun _ f => Hom.ext ((Category.id_comp f.hom).symm.trans f.unit_hom)

/-- The S-algebra over based sets with one point. -/
def pointAlgebra : pointedSmash.SAlgebra where
  carrier := ⟨mkAlg PUnit PUnit.unit, isSModule _⟩
  unit := toMk _ (fun _ => PUnit.unit) rfl
  mul := toMk _ (fun _ => PUnit.unit) rfl
  mul_assoc := hom_ext' fun _ => rfl
  unit_mul := hom_ext' fun _ => rfl
  mul_unit := hom_ext' fun _ => rfl

/-- The inclusion of a sphere S-module in its cone is injective. -/
theorem injective_inclusion (a : Cell.{0, 0} pointedSmash) :
    Function.Injective (fn a.inclusion) := by
  have h : Function.Injective (fn ((pointedSmash.smash.obj sphere).map a.inclusion)) := by
    have h := injective_sphereCell ⟨a.dim, a.sphere, a.cone⟩
    first
    | exact fun _ _ hxy => h hxy
    | simpa using h
    | (delta LSmashStructure.ModuleSpectrum.Hom.hom at h
       exact h)
  have hl (z) : fn (unitMapApp _) (fn ((pointedSmash.smash.obj sphere).map a.inclusion) z) =
      fn a.inclusion (fn (unitMapApp _) z) :=
    congrArg (fun k => fn k z) (pointedSmash.unitMap.naturality a.inclusion)
  have hi (M : Alg) : Function.Bijective (fn (unitMapApp M)) := by
    have : IsIso (unitMapApp M) := isIso_unitMapApp M
    exact ⟨Function.LeftInverse.injective (g := fn (inv (unitMapApp M))) fun z =>
        congrArg (fun k => fn k z) (IsIso.hom_inv_id (unitMapApp M)),
      Function.RightInverse.surjective (g := fn (inv (unitMapApp M))) fun z =>
        congrArg (fun k => fn k z) (IsIso.inv_hom_id (unitMapApp M))⟩
  intro x y hxy
  obtain ⟨x, rfl⟩ := (hi _).2 x
  obtain ⟨y, rfl⟩ := (hi _).2 y
  rw [h ((hi _).1 ((hl x).trans (hxy.trans (hl y).symm)))]

/-- In based sets a map from the free S-algebra on a sphere to the algebra `S` extends over the free
cell. -/
theorem exists_cell_extend (a : Cell.{0, 0} pointedSmash) (b : a.source ⟶ sphereAlgebra) :
    ∃ g : a.target ⟶ sphereAlgebra, a.map ≫ g = b := by
  classical
  obtain ⟨e, he⟩ : ∃ e : pointedSmash.freeSModule a.cone.spectrum ⟶ sphere,
      a.inclusion ≫ e = a.sourceι ≫ b.hom := by
    let φ : car (pointedSmash.freeSModule a.cone.spectrum) → Option Unit := fun z =>
      if h : ∃ x, fn a.inclusion x = z then fn (a.sourceι ≫ b.hom) h.choose else none
    have hφ (x) : φ (fn a.inclusion x) = fn (a.sourceι ≫ b.hom) x := by
      have h : ∃ y, fn a.inclusion y = fn a.inclusion x := ⟨x, rfl⟩
      exact (dif_pos h).trans (congrArg _ (injective_inclusion a h.choose_spec))
    refine ⟨toMk _ φ ?_, hom_ext' hφ⟩
    rw [← fn_base a.inclusion, hφ]
    exact fn_base (a.sourceι ≫ b.hom)
  obtain ⟨g, hg, -⟩ := a.isFree_target sphereAlgebra e
  obtain ⟨k, -, hk⟩ := a.isFree_source sphereAlgebra (a.sourceι ≫ b.hom)
  refine ⟨g, (hk _ ?_).trans (hk b rfl).symm⟩
  exact (a.sourceι_map_assoc g.hom).trans ((congrArg (a.inclusion ≫ ·) hg).trans he)

/-- In based sets the S-algebra with one point is no cell S-algebra: cell S-algebras have a map to
the sphere, and in the sphere `1` is not the base point. -/
theorem not_isCellSAlgebra_pointAlgebra : ¬ IsCellSAlgebra pointAlgebra := by
  rintro ⟨X, hX, ⟨c⟩⟩
  choose ext hext using exists_cell_extend
  obtain ⟨ψ, -⟩ := exists_cells_desc c (hX.to sphereAlgebra) ext hext
  have h := congrArg (fun k => fn k (some ())) ψ.unit_hom
  have h' : fn ψ.hom (pt _) = some () := h
  exact Option.some_ne_none _ (h'.symm.trans (fn_base ψ.hom))

end BasedSets

end CellSAlgebraSanity

end

import Canon.Lemmas.DerivedGeometry.Cells.Basic

/-!
# Towers of cell extensions

A rule that reads the cells to be attached in degree `m` off a state of the stage that has been
built gives a tower of extensions of a commutative dg algebra, the `m`-th step attaching cells of
degree `m` along cycles of the stage. The tower is assembled into one extension into which every
stage embeds as a retract of graded algebras.

* `DerivedGeometry.CellTower`: the rules.
* `DerivedGeometry.CellTower.extension`: the assembled extension.
* `DerivedGeometry.CellTower.embHom`, `DerivedGeometry.CellTower.retract`: the stages in it.
-/

universe v u

open CategoryTheory

namespace DerivedGeometry

open CellExtension

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A rule for attaching cells of every degree to a commutative dg algebra, the cells of degree `m`
read off a state of the stage that has those of lower degree. -/
structure CellTower (B : CommDGAlgCat.{u} k) where
  /-- The states of an algebra with the cells of degree less than the given one. -/
  State : ℕ → CommDGAlgCat.{u} k → Type v
  /-- The state of the base. -/
  base : State 0 B
  /-- The cells of a given degree. -/
  Cell {m : ℕ} {R : CommDGAlgCat.{u} k} : State m R → Type u
  /-- The cycle along which a cell is attached. -/
  cycle {m : ℕ} {R : CommDGAlgCat.{u} k} (s : State m R) : Cell s → R.obj.carrier
  cycle_mem {m : ℕ} {R : CommDGAlgCat.{u} k} (s : State m R) (c : Cell s) :
    cycle s c ∈ R.obj.deg ((m : ℤ) - 1)
  d_cycle {m : ℕ} {R : CommDGAlgCat.{u} k} (s : State m R) (c : Cell s) :
    R.obj.d (cycle s c) = 0
  /-- The state of the next stage. -/
  next {m : ℕ} {R : CommDGAlgCat.{u} k} (s : State m R) :
    State (m + 1) (ofCycles R (fun _ : Cell s => m) (cycle s) (cycle_mem s) (d_cycle s)).total

namespace CellTower

/-- An algebra with a state. -/
structure Stage {B : CommDGAlgCat.{u} k} (T : CellTower.{v} B) (m : ℕ) where
  /-- The algebra. -/
  R : CommDGAlgCat.{u} k
  /-- Its state. -/
  state : T.State m R

variable {B : CommDGAlgCat.{u} k} (T : CellTower.{v} B)

/-- The stages: the `m`-th has the cells of degree less than `m`. -/
noncomputable def stage : ∀ m : ℕ, T.Stage m
  | 0 => ⟨B, T.base⟩
  | m + 1 => ⟨_, T.next (stage m).state⟩

/-- The cells attached to the `m`-th stage. -/
noncomputable abbrev cells (m : ℕ) : CellExtension (T.stage m).R :=
  ofCycles (T.stage m).R (fun _ : T.Cell (T.stage m).state => m) (T.cycle _) (T.cycle_mem _)
    (T.d_cycle _)

theorem d_gen (m : ℕ) (p : (T.cells m).Index) :
    (T.cells m).total.obj.d ((T.cells m).gen p) =
      (T.cells m).incl.hom.toAlgHom (T.cycle _ p) :=
  CellExtension.d_gen (T.cells m) p

/-- The map from the base to a stage. -/
noncomputable def stageIncl : ∀ m : ℕ, B ⟶ (T.stage m).R
  | 0 => 𝟙 B
  | m + 1 => stageIncl m ≫ (T.cells m).incl

/-- The generators of the extension. -/
abbrev Index : Type u := Σ m : ℕ, (T.cells m).Index

/-- The degrees of the generators. -/
def degree (p : Index T) : ℕ :=
  p.1

/-- An arbitrary order of the generators. -/
@[reducible] noncomputable def indexOrder : LinearOrder (Index T) :=
  @linearOrderOfSTO _ WellOrderingRel _ (Classical.decRel _)

attribute [local instance] indexOrder

/-- The extension, as a graded algebra. -/
noncomputable abbrev target : CommDGAlgCat.{u} k :=
  freeExtension B (degree T)

/-- The image in the extension of a generator of a stage. -/
noncomputable def stageGen (m : ℕ) (p : (T.cells m).Index) :
    (target T).obj.carrier :=
  FreeExtension.gen B (degree T) ⟨m, p⟩

theorem stageGen_mem (m : ℕ) (p : (T.cells m).Index) :
    stageGen T m p ∈ (target T).obj.deg ((T.cells m).degree p : ℤ) :=
  FreeExtension.gen_mem (n := degree T) (⟨m, p⟩ : Index T)

/-- The maps of graded algebras from the stages to the extension. -/
noncomputable def embAux : ∀ m : ℕ,
    {φ : (T.stage m).R.obj.carrier →ₐ[k] (target T).obj.carrier //
      ∀ {N : ℤ} {x : (T.stage m).R.obj.carrier},
        x ∈ (T.stage m).R.obj.deg N → φ x ∈ (target T).obj.deg N}
  | 0 => ⟨(FreeExtension.incl B (degree T)).hom.toAlgHom,
      fun hx => (FreeExtension.incl B (degree T)).hom.map_mem hx⟩
  | m + 1 => ⟨algLift (E := T.cells m) (embAux m).1 (embAux m).2 (stageGen_mem T m),
      fun hx => algLift_mem _ _ (stageGen_mem T m) hx⟩

/-- The map of graded algebras from a stage to the extension. -/
noncomputable def emb (m : ℕ) :
    (T.stage m).R.obj.carrier →ₐ[k] (target T).obj.carrier :=
  (embAux T m).1

theorem emb_mem (m : ℕ) {N : ℤ} {x : (T.stage m).R.obj.carrier}
    (hx : x ∈ (T.stage m).R.obj.deg N) : emb T m x ∈ (target T).obj.deg N :=
  (embAux T m).2 hx

theorem emb_zero (a : B.obj.carrier) :
    emb T 0 a = (FreeExtension.incl B (degree T)).hom.toAlgHom a :=
  rfl

theorem emb_succ_incl (m : ℕ) (a : (T.stage m).R.obj.carrier) :
    emb T (m + 1) ((T.cells m).incl.hom.toAlgHom a) = emb T m a :=
  algLift_incl (E := T.cells m) _ (embAux T m).2 (stageGen_mem T m) a

theorem emb_succ_gen (m : ℕ) (p : (T.cells m).Index) :
    emb T (m + 1) ((T.cells m).gen p) = stageGen T m p :=
  algLift_gen (E := T.cells m) _ (embAux T m).2 (stageGen_mem T m) p

/-- The differentials of the generators. -/
noncomputable def val (p : Index T) : FreeExtension B (degree T) :=
  emb T p.1 (T.cycle (T.stage p.1).state p.2)

theorem val_mem (p : Index T) :
    val T p ∈ FreeExtension.deg B (degree T) ((degree T p : ℤ) - 1) :=
  emb_mem T p.1 (T.cycle_mem _ p.2)

/-- The derivation of the extension. -/
noncomputable def delta : (target T).obj.carrier →ₗ[k] (target T).obj.carrier :=
  FreeExtension.deriv (val_mem T)

theorem delta_mul {N : ℤ} {x : (target T).obj.carrier} (y : (target T).obj.carrier)
    (hx : x ∈ (target T).obj.deg N) :
    delta T (x * y) = delta T x * y + (N.negOnePow : ℤ) • (x * delta T y) :=
  FreeExtension.deriv_mul (val_mem T) y hx

theorem delta_incl (a : B.obj.carrier) :
    delta T ((FreeExtension.incl B (degree T)).hom.toAlgHom a) =
      (FreeExtension.incl B (degree T)).hom.toAlgHom (B.obj.d a) :=
  FreeExtension.deriv_coeff (val_mem T) a

theorem delta_stageGen (m : ℕ) (p : (T.cells m).Index) :
    delta T (stageGen T m p) = emb T m (T.cycle _ p) :=
  FreeExtension.deriv_gen (val_mem T) (⟨m, p⟩ : Index T)

theorem emb_d (m : ℕ) (x : (T.stage m).R.obj.carrier) :
    emb T m ((T.stage m).R.obj.d x) = delta T (emb T m x) := by
  induction m with
  | zero => exact (delta_incl T x).symm
  | succ m ih =>
    exact map_d (E := T.cells m) (A := target T) (emb T (m + 1))
      (emb_mem T (m + 1)) (delta T) (delta_mul T)
      (fun a => (emb_succ_incl T m _).trans
        ((ih a).trans (congrArg _ (emb_succ_incl T m a).symm)))
      (fun p => (congrArg (emb T (m + 1)) (T.d_gen m p)).trans
        ((emb_succ_incl T m (T.cycle _ p)).trans
          ((delta_stageGen T m p).symm.trans (congrArg _ (emb_succ_gen T m p).symm)))) x

/-- The extension. -/
noncomputable def extension : CellExtension B where
  Index := Index T
  order := indexOrder T
  degree := degree T
  val := val T
  val_mem := val_mem T
  d_val p := (emb_d T p.1 (T.cycle _ p.2)).symm.trans
    ((congrArg _ (T.d_cycle _ p.2)).trans (map_zero _))

theorem d_emb (m : ℕ) (x : (T.stage m).R.obj.carrier) :
    (extension T).total.obj.d (emb T m x) = emb T m ((T.stage m).R.obj.d x) :=
  (emb_d T m x).symm

/-- The values on the generators of the retraction of the extension to a stage. -/
noncomputable def retractValue : ∀ m : ℕ, Index T → (T.stage m).R.obj.carrier
  | 0, _ => 0
  | m + 1, ⟨l, p⟩ =>
    if h : l = m then (T.cells m).gen (h ▸ p)
    else (T.cells m).incl.hom.toAlgHom (retractValue m ⟨l, p⟩)

theorem retractValue_succ_self (m : ℕ) (p : (T.cells m).Index) :
    retractValue T (m + 1) ⟨m, p⟩ = (T.cells m).gen p :=
  dif_pos rfl

theorem retractValue_succ_of_ne {l m : ℕ} (h : l ≠ m) (p : (T.cells l).Index) :
    retractValue T (m + 1) ⟨l, p⟩ =
      (T.cells m).incl.hom.toAlgHom (retractValue T m ⟨l, p⟩) :=
  dif_neg h

theorem retractValue_mem (m : ℕ) (p : (extension T).Index) :
    retractValue T m p ∈ (T.stage m).R.obj.deg ((extension T).degree p : ℤ) := by
  induction m with
  | zero => exact zero_mem _
  | succ m ih =>
    obtain ⟨l, p⟩ := p
    by_cases h : l = m
    · subst h
      rw [retractValue_succ_self]
      exact (T.cells l).gen_mem p
    · rw [retractValue_succ_of_ne T h]
      exact (T.cells m).incl.hom.map_mem ih

/-- The retraction of the extension to a stage, as graded algebras. -/
noncomputable def retract (m : ℕ) :
    (target T).obj.carrier →ₐ[k] (T.stage m).R.obj.carrier :=
  algLift (E := extension T) (T.stageIncl m).hom.toAlgHom (T.stageIncl m).hom.map_mem
    (retractValue_mem T m)

theorem retract_incl (m : ℕ) (a : B.obj.carrier) :
    retract T m ((FreeExtension.incl B (degree T)).hom.toAlgHom a) =
      (T.stageIncl m).hom.toAlgHom a :=
  algLift_incl (E := extension T) _ (T.stageIncl m).hom.map_mem (retractValue_mem T m) a

theorem retract_stageGen (m l : ℕ) (p : (T.cells l).Index) :
    retract T m (stageGen T l p) = retractValue T m ⟨l, p⟩ :=
  algLift_gen (E := extension T) _ (T.stageIncl m).hom.map_mem (retractValue_mem T m)
    (⟨l, p⟩ : Index T)

theorem retract_succ_emb {l m : ℕ} (h : l ≤ m) (x : (T.stage l).R.obj.carrier) :
    retract T (m + 1) (emb T l x) =
      (T.cells m).incl.hom.toAlgHom (retract T m (emb T l x)) := by
  let ι' := (T.cells m).incl.hom.toAlgHom
  induction l with
  | zero =>
    exact (retract_incl T (m + 1) x).trans (congrArg ι' (retract_incl T m x).symm)
  | succ l ih =>
    refine DFunLike.congr_fun (algHom_ext (E := T.cells l)
      (φ := (retract T (m + 1)).comp (emb T (l + 1)))
      (ψ := ι'.comp ((retract T m).comp (emb T (l + 1)))) (fun a => ?_) fun p => ?_) x
    · exact (congrArg (retract T (m + 1)) (emb_succ_incl T l a)).trans ((ih (by omega) a).trans
        (congrArg (fun b => ι' (retract T m b)) (emb_succ_incl T l a).symm))
    · exact (congrArg (retract T (m + 1)) (emb_succ_gen T l p)).trans
        ((retract_stageGen T (m + 1) l p).trans
          ((retractValue_succ_of_ne T (by omega) p).trans
            (congrArg ι' ((retract_stageGen T m l p).symm.trans
              (congrArg (retract T m) (emb_succ_gen T l p).symm)))))

theorem retract_emb (m : ℕ) (x : (T.stage m).R.obj.carrier) :
    retract T m (emb T m x) = x := by
  induction m with
  | zero => exact retract_incl T 0 x
  | succ m ih =>
    refine DFunLike.congr_fun (algHom_ext (E := T.cells m)
      (φ := (retract T (m + 1)).comp (emb T (m + 1))) (ψ := AlgHom.id k _)
      (fun a => ?_) fun p => ?_) x
    · exact ((congrArg (retract T (m + 1)) (emb_succ_incl T m a)).trans
        (retract_succ_emb T le_rfl a)).trans (congrArg _ (ih a))
    · exact (congrArg (retract T (m + 1)) (emb_succ_gen T m p)).trans
        ((retract_stageGen T (m + 1) m p).trans (retractValue_succ_self T m p))

theorem range_emb_mono {l m : ℕ} (h : l ≤ m) : (emb T l).range ≤ (emb T m).range := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    refine ih.trans ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨(T.cells m).incl.hom.toAlgHom a, emb_succ_incl T m a⟩

/-- An element of degree `m` comes from the stage with the cells of degree at most `m`. -/
theorem emb_retract (hB : ∀ m : ℤ, m < 0 → ∀ a ∈ B.obj.deg m, a = 0) {m : ℕ}
    {x : (target T).obj.carrier} (hx : x ∈ (target T).obj.deg (m : ℤ)) :
    emb T (m + 1) (retract T (m + 1) x) = x := by
  suffices x ∈ (emb T (m + 1)).range by
    obtain ⟨y, rfl⟩ := this
    exact congrArg (emb T (m + 1)) (retract_emb T (m + 1) y)
  refine mem_of_mem_deg (extension T) hB (emb T (m + 1)).range
    (fun a => range_emb_mono T (Nat.zero_le (m + 1)) ⟨a, rfl⟩) (fun p hp => ?_) hx
  exact range_emb_mono T (Nat.succ_le_succ (Int.ofNat_le.1 hp)) ⟨_, emb_succ_gen T p.1 p.2⟩

/-- The map of dg algebras from a stage to the extension. -/
noncomputable def embHom (m : ℕ) : (T.stage m).R ⟶ (extension T).total :=
  ObjectProperty.homMk
    { toAlgHom := emb T m
      map_mem := fun hx => emb_mem T m hx
      map_d := fun x => (d_emb T m x).symm }

theorem embHom_apply (m : ℕ) (x : (T.stage m).R.obj.carrier) :
    (embHom T m).hom.toAlgHom x = emb T m x :=
  rfl

theorem incl_embHom (m : ℕ) : (T.cells m).incl ≫ embHom T (m + 1) = embHom T m :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a => emb_succ_incl T m a))

end CellTower

end DerivedGeometry
